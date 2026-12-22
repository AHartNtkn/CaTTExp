# Homotopy canonicity by marked gluing

> **Read with its corrections:** [homotopy-canonicity-marked-gluing-corrections-2026-12-22.md](../../archive/conjectures/answered/homotopy-canonicity-marked-gluing-corrections-2026-12-22.md).

## Result and scope

**Yes, with joining cells in $D$.** For a pasting context $\Theta$ let $e_\Theta$ substitute the universal diagram into ordinary CaTT terms. For every literal parallel pair $w,w'$ in $F(\Theta)$ and every closed cell $a:e_\Theta w\to e_\Theta w'$, there is a term $v:w\to w'$ over $\Theta$ and a cell $a\to e_\Theta v$ in $D$. At dimension zero take $v$ to be an object of $\Theta$. There is no recursive enumeration of all tower equivalences in this argument.

Here is the precise dependence on the inputs to the question.

* I use the core propagation and marked inverse conventions of Part I, §1, including DES-inv. In particular reversing a marked comparison gives an available marked comparison. This is distinct from merely having an unmarked opposite with a marked one-sided law.
* For 1–5 and for 1–6 with arbitrary bodies the proof uses the corrected rules, including strong descent, and the presentation results. It does not require the bound-model argument.
* For 1–5 with 8, and for 1–8, §§5–6 implement the span translation. A single carrier suffices. The key is to let all vertex sorts vary and encode them as fibres of a single endomorphism. This avoids a recursion rule over a fixed base.
* For 7 I use the sound fibrewise rule, including stability of the marking under transport. For 8 I read “the same for cells” as the coherent universal property, including the triangle. For 5 I use the compatibility of the glued strong maps and higher cells with lifts. These conventions and the places where they enter are detailed below.

The companions in this outbox are *Marked gluing I. Presenting the marked core*, *II. Relative completion and the clock*, and *III. Strong descent*. In particular II gives a counterexample in the unrestricted inductive ambient and III, §1 records exactly the partial descent clauses used. I use the revised correction, including the marks on naturality cells for cocartesian input.
<https://github.com/AHartNtkn/CaTTExp/blob/bee2f6ff1f8d2e8de14fc1c86ddac82fa056de7d/notes/conjectures/outbox/homotopy-canonicity-marked-gluing-correction.md>

## 1. The criterion

Work in every syntactic parameter context $\Xi$. Write $E=E_D(\Xi)$ for the marked oriented presentation of its core, $G=E(\top,-)$, $C$ for the inductive category of higher categories, and $L,R$ for the factorization of II. Use triples

$$
 (S,X,s:S\to GX),\quad s\in R,\qquad
 H((S,X),(T,Y))=[S,T]\times_{[S,GY]} E(X,Y).
$$

The brackets denote the lax hom with test parameter last. The maps are postcomposition and the action on global sections restricted along $s$. Composition pastes the two comparison squares on the ordered tensor of the input homs. All pullbacks use identifications, including their restrictions on every proper face. The projection on homs is right by II, §2. Equivalences in these pullbacks are detected jointly, since the spaces of complete equivalence data are empty or contractible and their formation commutes with limits. In particular the clock holds over the syntactic clock by II, §3.

Use the following sufficient condition on additional formers.

1. Lift the free shape to $(P,[\![P]\!],e_P)$ with its generating labelling, and the terminal to $(1,\top,*)$. Here $e_P$ names the universal labelling in the marked presentation. Both maps are right by completeness of the domains.
2. Over **each specified syntactic output**, including its comparison cells, solve the displayed rule at all relative boundaries. The solutions used together must be stable under substitution and transport along equivalences of inputs. A representing equivalence with its entire package of inverse data suffices, as does an initial object in a displayed category with cartesian change of base. Take a mark to mean the syntactic mark and an equivalence above it.
3. For a point binder require the test on displayed points to be invariant under those transports. For a model binder use the same lifting criterion in the finite span diagrams of §5, with the matching of §6.

This is a relative condition. For instance it makes no demand that all semantic families on a syntactic base are classified by syntax.

Here is how the last step works, with no assertion that the interpretation of an open term is a functor on arbitrary semantic substitutions. Present the projection by a fibration $Z\to Y$ in the inductive oriented presentation, with $Y$ the target of the strict unit of I. Pull the strict singular projection back along that unit from raw syntax. Use this core for substituted tuples. A solution in a relative homotopy fibre can be taken at the literal faces and literal image in $Y$. Indeed with compatible right frames the map

$$
 \mathrm{Hom}(D,Z_\bullet)\to
 \mathrm{Hom}(\partial D,Z_\bullet)
 \times_{\mathrm{Hom}(\partial D,Y_\bullet)}\mathrm{Hom}(D,Y_\bullet)
$$

is a Kan fibration by the realized boundary cofibration. Lift the identifying path and take the resulting vertex. Repeat for the entries of a telescope. Choices of universal data are made as packages, including the comparison with the prescribed solution. On input spaces where the packages are contractible this works coherently as well. Replace the family of packages by a fibration. It is a trivial fibration, so extend a section from previously fixed faces. Apply this on the simplicial replacement of the input diagram if compatibility along a diagram is required. Only inverse data with their laws are treated this way, never the space of all loops on a solution. Two independent inverse candidates, each with its one cancellation, give contractible fibres of composition with an equivalence. This explains the destructor case.

For strict substitution retain the actual syntactic tuple in this pullback. Interpret a head on the evaluated argument tuple, with a body interpreted on extensions of that tuple. Substitution into a body is restriction of the assignment on extensions. Choose representatives once for these inputs, with their comparisons to the coherent solutions. Evaluation after a composite and the two successive evaluations now use the same inputs by induction, with the core acting strictly. When using a variable model below, perform the construction for all context extensions together. Substitution of syntax takes the specified operations to their instances. The displayed input diagrams are pulled back on their parameters, and the representing computations compare the solutions over the same input. There is no requirement that $G$ itself commute with an extension of context by an equivalence.

In particular every closed cell of the free object has a displayed cell of $P$ at the displayed faces and a relative path from its image to the given cell. On a raw pasting term the displayed value is its usual chart in $P$ by the core comparison and the generating labelling. This statement includes simultaneous boundary paths by induction on the term. At any pair of such terms take the indicated fibre. The ordinary free shape charts supply a term $v$ at those literal faces representing the displayed cell up to equivalence, by the assumed free presentation. Applying $e_P$ and composing the relative paths gives a path at the original ends. By I, §2 it has a **marked term** representative there. The same argument for a vertex uses a generator of $P$. This proves the claim and hence the FHM conclusion. It does not require pretending that an arbitrary homotopy section on objects is a strict section of all operations.

## 2. Free shapes, tensor and weighted constructions

For reference, the unrestricted comma calculations are in *Homotopy canonicity for free objects*, §§2–3 and 6.1. We give the changes here. Its initial-algebra formula (8) is not used.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/conjectures/answered/homotopy-canonicity-free-objects-analysis-2026-12-22.md>

The free comparison $E([\![P]\!],X)\to[P,GX]$ is an equivalence. A labelling and a higher relative labelling can be represented one generator at a time with the given faces by I. Use the free lift and comparison with those faces. A marked labelling lifts marked by UP-inv. These give the relative surjectivity and reflection tests of I, so this argument applies to all dimensions. Thus mapping from the free triple gives $[P,S]$ for target $(S,X)$. The same reasoning works with marked finite cone conditions, representing exactly the entries required to be equivalences. In the case of a presentation by a finite Gray word of probes one can also curry successively.

The mapping **spaces** of $E$ are precisely the spaces of arrows and marked identifications supplied by I. Hence the coherent slot action along $D$ stipulated in 3 is the needed monoidal action there. For explicitness the pairing $m:GX\otimes GY\to G(X\otimes Y)$ is determined on labelled shape pairs by tensoring their classifying maps out of free shapes and using the shape equivalence of 3. The free comparison identifies the space of labels, including its paths, with this space of classifying maps. Compatibility with precomposition gives a cocone on the product of the two categories of labelled probes. Take its colimit using density and separate cocontinuity. The same calculation on any number of probes gives the iterated pairing, and the coherences agree by restriction to the tuples, which compute the mapping space out of the tensor. This uses the coherent monoidality on shapes in the correction. The construction never tensors a tower-only identification in a slot.

For a map $a$ write $\widehat a$ for the right factor over its specified codomain. Use the following displayed objects, with $M$ the indicated weight and $B$ the syntactic output.

| construction | displayed part over $GB$ |
|---|---|
| tensor | $\widehat{m(s\otimes t)}$ |
| left residual $X\backslash Y$ | $(S\backslash T)\times_{S\backslash GY}GB$ |
| right residual $Y/X$ | $(T/S)\times_{GY/S}GB$ |
| limit | $(\lim^M S_i)\times_{\lim^M GX_i}GB$ |
| colimit | right factor of $\operatorname{colim}^M S_i\to\operatorname{colim}^M GX_i\to GB$ |

The maps out of $GB$ use evaluation or the chosen cone. Rightness follows by II. For the two reflected rows test over a fixed syntactic output map to $Y$. Extending a square into $T\to GY$ is orthogonality. With any parameter $K$ use the left unit tensored with $K$ in its stipulated position. Taking fibres over all proper faces proves the relative assertion, even for a noninvertible parameter cell. In particular a further tensor factor or a substitution of blocks leaves this computation unchanged. Hence the representing multimaps and their coherent substitution are those of the ordinary comma construction. For the residual rows transpose the evaluation square with the test block in the original position. For the limit row an arrow over a specified map is a displayed cone and an identification with the given cone after projection. The colimit row before reflection is dual, using maps **out of** the displayed colimit and comparison in the hom into $GY$. The identification of cones includes all weight incidences and marked mixed tests by joint detection of equivalences. Thus all rows lift the stated comparisons and inverse lifts, with their laws. This proves 1–3 with the corrected naturality.

## 3. Signatures

Fix an actual algebra $M$. Use right maps over $GM$ for the carrier. Construct each displayed source $S'(U)$ over $G(SM)$ and target $T'(U)$ over $G(TM)$ recursively by §2. A displayed operation is a square over the specified operation with its identification. A cell is a lift in the corresponding hom over the specified cell with the prescribed boundary. Require an equivalence in the displayed component for a marked entry. This is the slice construction of §34.7, with reflection at positive colimit and tensor steps.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/kernel-soundness.md>

Here are the existence and substitution checks.

* The carrier category is presentable by II. Along the telescope every source is accessible, since the weights are fixed and small, the tensor is cocontinuous, and the reflections and right adjoints used are accessible. The diagram for a limit mentioning earlier operations is functorial on **strong maps of the earlier telescope** by pasting their squares. The same holds for homs at the chosen points.
* Targets preserve limits there, computed in the fixed slices. For the carrier this is creation of limits by right maps. The terminal target is terminal in its slice. Weighted limits, right adjoints in their result and change of base preserve limits. Fixing the earlier points is change of base along the compatible point sections. More explicitly for a diagram of algebras first take the limit of carriers, then take the compatible points there. Its hom is the pullback of the limit of arrow objects at those points. This proves the induction also for varying boundaries.
* To adjoin a map use the pullback of the arrow category along the two evaluation functors, pulling the target back over the specified operation. For a cell use evaluation of a disk with its boundary fixed, or transpose into the corresponding cotensor and take the fibre over the boundary pastes. These are accessible constructions. For strong maps the comparison squares in these constructions are identifications. A cone of earlier models has an induced operation on the limiting carrier by mapping its source to the sources of the diagram and using the limit property of the target. The same mapping-space calculation with the entire disk gives the cell and its boundary, and identifies maps into this cone with compatible maps. Hence limits are created successively. An invertible cell stays invertible, since after restriction to the source at the limit it is a compatible equivalence in the target limit. An invertible **operation** needs preservation of limits by the source too, exactly the correction to 4. Equivalence conditions are accessible, for instance by adjoining contractible equivalence packages and forgetting them. Thus the resulting accessible complete category has an initial object by the adjoint functor theorem.
* For a strong map $f:M_0\to M$ pull back the carrier along $Gf$. For every target the new displayed value is the pullback of the old one over $G(TM_0)\to G(TM)$. Prove this by the same limit calculation with a single base change, including the sections for homs. Sources have the forward comparison by functoriality on the preceding strong squares. Compose with it and use the target pullback to define the operation, with the given structure comparison of $f$. This defines cartesian change of algebra, since the target calculation identifies exactly the mapping spaces of lifts. For a marked map entry the source comparison is also cartesian, so it pulls back an equivalence. For a marked higher cell precomposition preserves the equivalence. All these arguments are relative to the previously defined entries.

Over the syntactic initial model $M_0$ take this displayed initial algebra $U_0$. The space of recursions over a given $f$ is the space of strong maps from $U_0$ to the pulled-back displayed algebra. It is contractible. Taking the family of these spaces over the prescribed identifications gives all recursion comparisons. This proves 4 exactly at the space level. It also explains the need for both target restrictions. Nothing requires an initial hom category for lax transformations.

Part III, §2 now supplies 5. The criterion of §1 already gives the first fallback.


## 4. Point dependence

A point of a triple is represented by $a:\top\to X$, a displayed point $z$ and an identification $s z\simeq a$. Two such descriptions of the same point are related by an equivalence of displayed points and **marked** syntactic comparison, including the identification between their squares. This follows by taking the fibre of the free comparison for a point and applying I. It holds also in parameter contexts.

Use simultaneous induction on term formation and evidence, with the following transport assertion. An equivalence of substituted data (including the comparisons of the earlier entries of a telescope) transports the output objects by equivalences, and the output cells with their boundaries by identifications after that transport. In syntax these comparisons lie in $D$. For the core this is composition on mapping spaces, or equivalently the strong-cylinder action of *Diagram parametricity*, round 6, Q1 and Q3.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/conjectures/answered/diagram-parametricity-r6-2026-12-15.md>

Here are details of the induction.

* Transport an input diagram by its comparison and transport a universal element with it. For limits, colimits and transposes its image in the representing problem for the new input gives the desired map. Transport back to get an inverse. The two composites lift the identity comparisons and are identified with identities by uniqueness. The identical proof in the fibres on prescribed faces gives transport of all the cells. Use UP-inv at a marked lift. For tensor slots this is the stipulated coherent action. For an algebra the parameter equivalence gives inverse changes of the telescope of operations, so that both transported initial algebras are initial in the same category. Use contractibility of strong map spaces and the same argument in the displayed category. For descent use Part III, §1 for the lifted identification and §2 upstairs. For localization use the two preserving maps and the uniqueness of their extensions. For the model binder use §6 at the smaller body, transporting the whole representing package. In each case composition of transports is comparison of the same solutions, so the relative fibre argument of §1 also gives the higher identifications.
* Transport an inverse with its one-sided law as a point of the fibre of composition. Apply this to each side and to the witnesses recursively. This works for a destructor whose outputs are specified independently in the syntax. A finite proof of a mark transports by pasting the conjugating cells onto the laws. For a clock the translated premises give the same word diagram with the structural pads. Equivalently use invariance of the conclusion under a marked change of faces. All changes of representatives use Part I, §1.
* For the Full step the induction for the **body**, including every object occurring in it, has already given transport at equivalent points. Its test is consequently a union of components. This argument applies first to the syntactic test, then to the joint test on displayed representatives. Carry the representing condition of Full itself across the resulting equivalence of predicates. More explicitly the map to the other ambient object satisfies introduction at a variable point of the source Full, by use and the transported test. Lift it and the reverse map. Full faithfulness and UP-inv lift the two inverse laws and their higher comparisons. The wide case uses the same calculation on retained disks. This proves the transport assertion for the new head without presupposing invariance of the formula being defined.

For $i:B\to X$ the syntactic subobject use

$$
                        S'\times_{GX}GB .
$$

For Full, $S'$ is full on the passing displayed points. It is enough to run the displayed test where the base test holds, with the base test included in the predicate. The wide case takes the indicated core of $S$ with retained faces. The inclusions into $S$ are right by the tower test. For Full all the cells at retained points are present. For the wide case a missing equivalence with retained boundary cannot occur. Thus the formula is right over $GB$. Use gives the downstairs mark on the specified factorization and the displayed equivalence by construction. For introduction over $h:W\to X$, every displayed point of the domain is represented as in the first paragraph, so the generic premise at that substitution proves the test there. The square of $h$ and the given downstairs factorization give the arrow to the pullback. Full faithfulness handles higher cells. For the wide case test the whole disk, including its mixed entries, by the free probes. These proofs are stable under transport by the preceding induction. They supply the second fallback.

In the obstruction of the question the two names would have to be joined by a marked equivalence. Evaluation and conjugation would then mark $g$. In its absence the two tests are allowed to differ.

## 5. Positive signatures on spans with just one carrier

Here is a construction of the part of span translation involving initial algebras. This is relevant even to the fallback **without** either subobject rule. Simply writing down an initial algebra over the two end carriers might use a base projection not allowed by 4. Instead first let **all** the carriers vary.

### 5.1 A finite family of sorts

Consider a finite, many-sorted version of the corrected grammar, with variable sorts $Y_i$ and only the original fixed parameters. It is enough that replacing the sorts by finite limits of an earlier single-sort telescope keeps targets in the target grammar. All finite limits here include ordinary pullbacks with invertible comparison, as in the signature and base-change rules. We show how to get the required initial object using 4 with a single sort. This construction uses only the discrete-index part of 5.

Use the following preliminary single-carrier signature $A$ on $X$:

$$
 d:X\to X,\qquad t_*,t_i:\top\to X,\qquad
 d t_*\simeq t_*,\quad d t_i\simeq t_* .
$$

The last entries are declared invertible cells. For an $A$-algebra put

$$
                    P_i X=X\times_{d,X,t_i}\top .
$$

These are **target** expressions as well as sources. The free construction on a tuple $Y$ is

$$
        J Y=\coprod_i Y_i\ \amalg\ \coprod_i \top_i\ \amalg\ \top_* .
$$

Use the point inclusions and send each $Y_i$ constantly to $t_i$ and every named point to $t_*$. There is a natural equivalence of spaces

$$
      \operatorname{Map}_A(JY,X)\simeq
                  \prod_i\operatorname{Map}(Y_i,P_iX).
$$

Indeed the map and comparisons on the named summands are prescribed up to contractible choice by preservation of the points and of the two kinds of laws. In detail choose their images with identifications to the specified points. Then the comparison for $d$ on each named summand has its value prescribed, **with an identification to it**, by preservation of that summand's law. These choices cancel. On $Y_i$ the remaining data are exactly a map $h_i$ and $dh_i\simeq t_i!$. This computation works on paths of the data as well.

The unit $Y_i\to P_i JY$ is an equivalence. Here is a proof using only pseudo descent. Products with the initial object are initial by pulling back the empty colimit along the fibration to the terminal object. Thus any object mapping to the initial object is initial, being a retract of such a product. The empty fibration is consequently available over every summand (its input object for lifting maps to the initial object). Glue identity over the $i$th named point and the empty fibrations over the other summands. Pseudo universality identifies its total and map with the inclusion $t_i$. The restriction comparisons identify its self-pullback with the point and its other restrictions with the empty object. Now pull the **domain** coproduct presenting $d$ back along this fibration $t_i$. Piecewise it gives $Y_i$ on the $i$th variable summand and the empty object everywhere else, since the extra point receives all the named summands. Pseudo universality proves the unit assertion with the canonical map. This avoids any hypothesis about universality of an arbitrary lax colimit.

Append to $A$ the desired signature with each $Y_i$ replaced by $P_iX$. All transition maps have variable targets and all added inverse declarations obey the original source restriction. Write $P,J$ also for the resulting functors on structured models. To apply $J$ transport the structure along $Y\simeq PJY$. The mapping-space calculation persists on models. Indeed the extra entries of a strong map are precisely the squares and successive identifications for its $P$-image. Take the same fibres along the telescope on both sides of the calculation. Thus $J$ is fully faithful and left adjoint to $P$ on models.

Let $I$ be the single-carrier initial algebra of the appended signature. The counit $JPI\to I$ has a section by initiality of $I$. After applying $P$ the counit is an equivalence by the unit calculation. The other composite, an endomorphism of $JPI$, is therefore identified with the identity by full faithfulness of $J$ and the unit. Hence $I\simeq JPI$ and $PI$ is initial by testing against $JY$. All uses of initiality here involve spaces. All maps, the adjunction comparisons and the resulting recursion comparisons can be made by the displayed coproduct, pullback, descent and recursion terms in the parameter context, with their marks. The same proof works in the gluing, or one can use §3 directly for a finite product of carrier slices.

### 5.2 The diagram signature

Let $J$ now denote a finite power of $0\leftarrow r\to1$. Work also on its outgoing cosieves and with further span factors. Arrows of an object diagram are maps. Squares for maps of diagrams have invertible comparison, and analogously in higher dimensions. For an internal hom use the compatible-family object on the outgoing cosieve, with the two residual orders kept separate. For one span, in the order $[A,X]$, its middle value is

$$
 [A_r,X_r]\times_{\prod_e[A_r,X_e]}\prod_e[A_e,X_e],
                    \qquad e=0,1 .
$$

In general take the finite end on the cosieve (compatible entries on objects, identifications on edges and their coherences on chains). This is the diagram residual by transposing a map of diagrams and its squares. The same formula gives fixed-weight cotensors. For a constant extra span direction the new compatibility data are determined by the apex datum with contractible choices at the ends. For a graph in the result and a constant extra argument the formula gives the graph of the induced map. Indeed the end entries are its composites with the two legs up to specified identifications. These assertions hold with the whole old diagram as parameter.

Use a sort for each vertex, maps for the legs and invertible composition comparisons with the finite higher coherences. In a power of the span the nonidentity chains have bounded length. One can use the free coherent resolution with a composition identification for a two-step chain and a higher identification for each longer chain, attached along the boundary of its cube of subdivisions. Degeneracies use the units. This describes coherent diagrams by the ordinary homotopy coherent nerve. Equivalently iterate the arrow and span diagram construction, which adds no infinite lists of generators.

Adjoin each operation component, its strong squares and their higher comparisons along the preceding diagram. Targets at a vertex are built from the sorts by finite limits, the indicated homs and cotensors by fixed parameters. In particular the compatibility objects above use **variable** end sorts. The square on an operation at a leg has source the source at the earlier vertex and target the target at the later vertex. Further comparisons have the same target restriction. For a marked operation the source also has target form, so all its components may be marked. A marked cell is tested componentwise. For a hom at chosen points insert the earlier point comparisons before taking the fixed-end limit. In particular a hom in $P_i X$ can be expressed by the arrow cotensor of $P_i X$ pulled back at the two points. This uses just finite limits and a fixed cotensor even if the primitive hom target is allowed only for $X$ itself. Each of these instructions is an instance of the finite signature just encoded. Sources with tensor and colimits are computed pointwise at those steps. This proves admissibility, including for a limit over maps built from preceding operations. It constructs an initial diagram algebra.

Restriction to an outgoing cosieve preserves this initiality. Here is the verification needed to use prescribed ends. Extend an algebra on the cosieve by right Kan extension of its carrier, adjoining one missing vertex $j$ at a time, successors first. At $j$ use the limit of the strict successor diagram. For a target expression its value there is the limit of the successor targets. For the carrier this is the definition, for terminal and finite limits it follows by commuting limits, and for chosen homs by fixing the compatible points. For the end formula, a compatible family on successors already determines the $j$ entry since its target is a limit and all its projections are specified by precomposition with the parameter legs. The same holds on the higher identifications. Thus for each operation the maps to successor sources followed by their operations give the unique compatible operation at $j$ up to contractible choice. This includes cell entries by the relative assertion, and marked operations since their sources obey the same matching formula. The same mapping calculation proves the right adjoint property on strong maps. This proves the restriction claim. It also works in displayed slices over a prescribed syntactic diagram by pulling back the matching limit along the given map of its base, using §3. Equivalently use §3 for all the sorts and transitions together and use this right adjoint with the targets pulled back.

Consequently the actual end solutions can be retained using their unique initial-object identifications, with all proper faces fixed. Initiality on a constant new span direction is given by the constant old initial model. Maps from it into a span of models are cones on contractible mapping spaces. For this argument the fixed parameters are constant in that direction, so the residual formula reduces to the pointwise one, also for varying result diagrams. This proves identity extension for this step.


### 5.3 Translation of the other rules

Use the construction simultaneously on all cosieves. In gluing, an object diagram is a syntactic diagram, a displayed diagram of right maps to its image under $G$, and the coherent squares. The hom of diagrams uses the compatible-family construction. Its projection to the syntactic hom is right, since the compatibility end is a limit of cotensors of the pointwise hom projections, over the corresponding prescribed comparisons. Equivalently impose the squares one chain at a time by pullbacks. This gives the relative comparison spaces needed for §1. Here are the translation details, including which marked cells they use.

* For a core head use the strong cylinder on its inputs. Round 6 cited in §4 gives it relative to the input faces and compatible with composition. Upstairs use the same operation on the diagram of squares. For inverse data the transition is the mate under the two chosen inverse packages. Their law comparisons are obtained by the relative inverse fibres. This yields the clauses for core substitutions by pasting.
* Use constant free shapes, pointwise tensor and pointwise weighted limits and colimits, and the end formula of §5.2 for either residual. For example the leg of a limit is induced by its cone transported to the new diagram. Its structural square is the computation comparison. The compatibility on a chain follows by applying the same equivalence of cone problems to that chain's boundary, and similarly for the colimit. For residuals the structural cells are the projections and their incidence identifications. Slot coherence is tested on the compatible squares using the ordered pairing of §2. The changing object legs themselves are arbitrary maps. The transformations to which slot functoriality is applied are the **invertible squares**. No operation on arbitrary lax transformations in a slot is being inferred.
* At $j$ for Full use iterated full subobjects imposing the translated test at every $l$ in the outgoing cosieve of $j$, on the image of the variable point along $j\to l$. Here the $l$ test uses that point's induced family on the outgoing cosieve of $l$. These are finitely many actual body terms by induction and substitution. The condition for the leg to $j'$ follows by restriction to a smaller list, with the two ways of carrying the point identified by the diagram comparisons. Section 4 supplies invariance of **the whole test**, even when an object in it depends on the point. The leg and all its squares therefore lift by full faithfulness and UP-inv. A generic point in the diagram means a compatible family. Introduction at $j$ uses the family generated by a point at $j$ on its cosieve, with precisely these images. Conversely use at each vertex gives the test there. The same construction on the joint predicates gives the displayed solution over those iterated inclusions. For the wide rule the retained cells already have retained images, so the pointwise rule suffices with the mixed test on disks.
* For descent take the vertex solution. Along $j\to l$ first pull the solution at $l$ back along the map of bases. The transition of the descent datum gives the strong map to this pullback by descent for maps. Its computation identifications are marked. For a square of fillers, the restricted square is a pasting of computation and input identifications. Lift that comparison with the required faces by higher descent. It is marked by III, §1, as are the successive comparisons on chains, by the identical argument applied to their prescribed boundaries. The mixed comparisons along the index are required throughout. This constructs the diagram over the changing bases. Upstairs use the equivalence on compatible families and triangles in III, §2, including its relative mapping calculation. For localization take the map on the preserving transition followed by the comparison to the pulled-back localization. The first map is strong by 7, the second is an equivalence by base change. Their structural comparisons come from the universal property of localization under the unit. Its fully faithful restriction on inverting maps gives the chain coherences. Part III, §3 proves the same statement for the reflected outputs.
* For marks use simultaneous induction on the evidence. Declarations are imposed at every vertex. Structural marks use propagation, inverse introductions use the transported laws, and the clock has the same finite witness list at each vertex, with the translated comparisons for its words. Use II for the displayed part. Comparison cells for the above operations have just been constructed with their marks. For UP-inv use the indicated full faithfulness on relative cells, and III, §1 for partial descent. At the binder a marked input is evaluated at an initial diagram model and conjugated by the comparisons in §6. Thus one gets both the marks of the terms and the marks of their transition **comparisons**. There is no demand that an object leg, for instance a recursion map, be invertible.

All clauses are relative to outgoing faces. More explicitly use the cube category generated by end inclusions and projections of the span powers. Its inverse maps delete coordinates and its direct maps insert ends, with the unique normal form obtained by first deleting and then inserting. To implement the frame construction of §1 on the opposite category, use Reedy fibrant diagrams and a relative Reedy fibration for the projection. At a new cube attach to the matching object the already chosen data on its end faces, which agree on intersections. For a degenerate input use the chosen lift at the unique nondegenerate root pulled back by its projection. For a new input the lifting test is the test of §1 with the relative matching fibration in place of $Z\to Y$. For the structural fibrant fillers this is a trivial cofibration against that fibration. For a specified head it is the relative package calculation, followed by straightening the identifying path with the matching faces fixed. This permits strict restriction of the core choices. The identification of a syntactic translation on constant inputs with the corresponding degenerate diagram uses the comparisons below. On adding a constant span direction their comparison with the constant translation uses the same representing problems. For Full repeated tests are equivalent by §4 and introduce no data by full faithfulness. For descent the constant solution has the prescribed restriction, with the marked comparison just proved. For the other rows this is the end calculation, the universal comparisons, and §5.2. For composites paste the comparisons. These identifications are part of the construction, including in the interpretation of an outer parameter. This gives identity extension up to $D$, not a definitional computation equation.

## 6. The bound model and the prescribed computation cell

Write $F(M)$ for the object representing the cones at $M$ by 2, so $\Phi_M(W)$ is represented by maps $W\to F(M)$. Use the following induction simultaneously for each old diagram shape $J$, each syntactic context extension and each body dimension with its faces prescribed. We explain the construction since checking only existence of a path between two values of the body misses a comparison in the gluing square. The matching identity is the one suggested in *Second reading*, §§3.1–3.4.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/reviews/c5plus-gluing-second-reading-2026-12-22.md>

Let $M$ be the initial diagram model and $h_\sigma:M\to\sigma$ its strong map. The graph with apex $M$ and legs $1,h_\sigma$ is a model for the signature in one extra span direction with constant parameters. To check this claim follow the telescope. A source or target expression takes this graph to the graph of its induced map, by pointwise computation and the constant-argument calculation of §5.2. At a limit of earlier arrows use their strong squares, and at a hom use the two earlier point comparisons. Thus on adjoining an operation the required square on the second leg is exactly its strong-map comparison. On a cell it is the given relative comparison between the boundary pastes. This proves the assertion with data and marks, also upstairs. The assertion concerns graphs of **models** in the positive grammar. An arbitrary inner object in a body, such as $[X,X]$, can have an entirely different span.

Interpret the smaller body $c$ on this graph. Identify the parameter $W$ by identity extension, using its independence from the model. Identify the target by the graph calculation. Invert the first leg comparison and paste the second. This gives

$$
             \nu_\sigma(c): F(h_\sigma)c[M]\simeq c[\sigma].
$$

At the variable model this is syntactically a term $\kappa$ of the extended context. Substitution gives $\kappa[\sigma]\simeq\nu_\sigma(c)$ relative to the ends. Indeed the graph, its structure entries and constant parameter comparisons are built by substitution of the very same formulas. The only changes if ends have been fixed separately are comparisons of universal solutions over those ends as in §5. Putting the chosen displayed recursion above the syntactic one gives the displayed graph and hence the displayed comparison over this path. This is the induction step that uses the additional span. An inner binder has already been treated for every shape. No recursive call interprets the newly constructed term $\kappa$.

**First normalize the representing object.** Downstairs let $B=\forall\Delta.\Phi$ and write $\pi_\sigma:B\to F(\sigma)$ for its legs. Put

$$
 q=\Lambda(F(h_{\rm var})):F(M)\to B,\qquad
 \rho_\sigma:\pi_\sigma q\simeq F(h_\sigma).
$$

Here $\rho$ is the corresponding computation comparison. An inverse of $q$ is $\pi_M$. One composite is the identity by $\rho_M$ and initiality. For the other use the cone comparison $F(h_{\rm var})\pi_M\simeq\pi_{\rm var}$, naturality in the apex and $\eta$. These are all marked, also for cells of cones. In diagrams one can first take $F(M)$ as the representative, and use these identifications at the prescribed ends. Explicitly replace the vertex objects by the equivalent representatives and conjugate the diagram legs and their comparisons. The same method applies to the displayed representative using the base equivalence $Gq$ and change of base of right maps. Its legs are induced by the displayed recursion over the syntactic recursion, with comparison $\rho$. For the carrier instance one can simply identify $B=M$.

For $f=q c[M]$ put $\kappa'=\kappa\circ(\rho_{\rm var}\,c[M])$, an identification from $\pi_{\rm var}f$ to $c$. At the syntactic output define

$$
 \theta_c=\eta_f\circ(\Lambda\kappa')^{-1}:\Lambda c\simeq f .
$$

The cell $\Lambda\kappa'$ is marked by UP-inv, or by applying the cell action to its inverse and the two laws. Naturality of computation on the cell $\kappa'$ gives

$$
 \beta_\sigma(c)\circ(\pi_\sigma\,\Lambda\kappa')
       \simeq \kappa'[\sigma]\circ\beta_\sigma(\pi_{\rm var}f).
$$

The triangle identifies the last computation on the right with $\pi_\sigma\,\eta_f$. Consequently

$$
 \boxed{\displaystyle
 \beta_\sigma(c)\simeq
       \nu_\sigma(c)\circ(\rho_\sigma\,c[M])\circ(\pi_\sigma\,\theta_c).}
$$

The comparison is by $D$ and the change $\theta_c$ of the input map is **independent of $\sigma$**. For a diagram the calculation at a prescribed end uses its own binder. At a new vertex use the normalized representative and evaluation at the initial diagram model, transporting the prescribed ends by the displayed formula. Thus one does not apply a primitive syntactic binder to a diagram of nonconstant parameters. Its translated introduction is evaluation, and the formula is what licenses replacing the end values by the actual introductions. The diagram of $\nu$ is supplied by translating the smaller body on the diagram graph. The same description works on each intersection of faces since the changes depend only on the restricted data.

Use the displayed value $c[M]$ with this transport as the displayed introduction. The boxed identification gives exactly its computation square over the specified $\beta_\sigma(c)$. To check the rest of the package, identify the cone with the normalized one by the cone law at $h_\sigma$ and evaluation at $M$. Its composition and unit laws are the cone laws applied to the strongly identified composites out of $M$. For the body $\pi_{\rm var}g$ the graph calculation is the cone comparison along $h_\sigma$ applied to $g$, since those are the structural cells of that body. In the normalized coordinates evaluation of this body is $\pi_M g$ and the return identification is $q\pi_M g\simeq g$. Choose the latter comparison by applying $\Lambda$ to the cone comparison and then $\eta$, as in the proof that $q$ is an equivalence. Substitution in the formula for $\theta$ now cancels the inverse of that same $\Lambda$ comparison, giving $\eta_g$ by naturality of $\eta$ in $g$. Equivalently the counit in the normalization can be chosen as $\theta_{\pi_{\rm var}1_B}^{-1}\eta_{1_B}$ in diagrammatic order, and whiskered by $g$. The triangle at $1_B$ identifies its projections with the cone comparisons. Naturality in $W$ follows by precomposing the graph calculation and using compatibility of $\Lambda$ with precomposition and $\eta$. For higher bodies perform the calculation with the disk parameter and take its fibre over the prescribed faces. All identities used are identities of the universal-property data, so the same construction gives their higher identifications. These are the usual coherent clauses of representability, spelled out in §2 of *Binder representability*.
<https://github.com/AHartNtkn/CaTTExp/blob/7e1e5b6b91e22cbb0ec0182c3bd9721f772a3a6a/notes/binder-representability.md>

To see the compatibility with a further strong map $k:\sigma\to\tau$, use the same computation with the old diagram enlarged by the graph of $k$ in one direction. The initial model is constant in that direction. Its recursion into the graph has legs $h_\sigma,h_\tau$ and the initiality comparison $k h_\sigma\simeq h_\tau$. Apply the smaller body on the graph of this **diagram recursion** in the next direction. Taking the two end faces gives the two calculations of $\nu$. The leg square of the comparison in the old direction is exactly their compatibility with the body comparison for $k$, with that initiality comparison pasted in. Repeating on a graph of a diagram map gives the higher squares with those restrictions. This argument compares the computations while retaining both factors. It requires no assertion that a residual preserves composition of arbitrary relations.

This step establishes identity extension for the binder too. In the extra constant direction the initial algebra, graph and body are constant up to the identifications already constructed. The normalization and change of input then use the same formulas on both legs. Likewise transport of an equivalent parameter tuple acts on the entire graph calculation and on the two universal comparisons. This closes the simultaneous induction of §§4–6. In particular the proof does not appeal to a uniqueness theorem for noninvertible cells between algebra maps.

## 7. Answers

* **1 and 3.** Apply §1 after §3, after §4, or after §6 omitting the unused rows. In all three stages the joining cell has finite evidence. With all the rows present the same proof gives the result for 1–8.
* **2(a).** Part I gives the marked presentation and strict comparison. It does not identify the marked and coinductive presentations on arbitrary objects.
* **2(b).** Part II gives the failure of the unrestricted ambient, the absolute solution $Q$ if reflection is dropped, and a relative localization sufficient for the proof. The latter validates the clock over its marked syntactic instance. There is no claim that every inductive category satisfies a new absolute clock axiom.
* **2(c).** Sections 1–4 and Part III give the relative constructions, including the partial descent argument and the use of precisely the available slot paths.
* **2(d).** Sections 5–6 give the span argument. The comparison with the specified computation is after the single change of introduction displayed in the box. Dropping that change would in general even change its source.
