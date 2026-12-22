# Lax cotensors and pushouts. What higher marks have to do

**Scope.** Q1 and Q2 for full T remain open here. There is an exact negative result for a fragment that still includes all the shapes, restrictions, comparisons and pseudo pullbacks in the questions. Section 5 explains a specific failure of the model for full T. Section 6 gives a necessary and sufficient additional rule for Q3, without assuming the missing negative result.

**Follow-up results.** The following notes separate the steps that can be derived from the remaining marking problem.

* `lax-cotensor-pushouts-suspension.md` gives a marked left inverse for every suspension comparison in T. Consequently only the **first** clause of §6 is needed for Q2. With the canonical probe equivalence, the other direction reduces to the two local comparisons (1) and (D).
* `lax-cotensor-pushouts-change.md` uses nonconstant marked 2-generators to prove (1) at the terminal apex. At any apex $W$, failure of (1) would require a loop on $1_W$ whose action absorbs a nontrivial marked automorphism modulo marked 2-cells.
* `lax-cotensor-pushouts-gluing.md` proves the two extension steps inside a single hom. For subcomputad inclusions it proves Q1 with just the extra positive-factor operation clause, using free-context coherence results. This removes the finite inverse introduction and marked presentation assumptions of the earlier sufficient condition. It also covers Q2 without a probe assumption.
* `lax-cotensor-pushouts-relative-check.py` checks the signed cylinder calculation and the group calculations on finite examples. Neither Python script checks derivations in T.

Write $T_1$ for T with *index marks* allowed on edges only. Keep all dimensions of diagrams, cone cells, modifications, the prescribed-boundary lifts, the comparison marks and destructors. Use the coherent convention for a marked edge, so modifications have marked components over that edge. In particular this is the pseudo pullback convention. In fact the model below admits more. Allow arbitrary marks in dimensions at least three. Allow a marked 2-generator whenever its two attaching paths have identical linear actions in the model, for example on constant diagrams with identity structure. If no edges are marked one may allow all higher marks without restriction, since no translation is then needed. These conditions apply separately to each diagram used.

**Theorem.** In these fragments the exact class guaranteed by the rules is empty overlap. A single model refutes the assertion for every nonempty overlap. This includes the suspension formula for each $j\geq 1$. Even for a span of identity shape maps, replacing the restriction terms defined by $\Lambda$ by identity terms changes the problem. A proof for full T must use an ingredient missing from this fragment.

The distinction that matters is between a marked **map comparison** and its action on **cells**. Rule 3 does not mark a Gray interchanger on account of a marked input. Whiskering a marked cell by a map preserves its mark. Crossing it with a positive-dimensional cell in another hom is a different operation. Nor is there a rule introducing the judgment from arbitrary inverse data. The model below fails both additional tests.

## 1. A small example to keep in mind

Use hom dimensions throughout. Take an object $Y$ with one state and a bit of loop data. Maps into $Y$ can act on loops. There is a marked comparison between the identity and the endomap that kills the bit. Its naturality square at the nonzero loop exists, but the square is unmarked.

The chosen map lift into a limit will discard the action on loops. The lift **between prescribed maps** will retain the supplied loop data exactly. Thus the map lift of the universal cone can be compared to the identity by a marked cell, and the triangle holds. On the other hand, in a pseudo pullback of two maps killing loops, a bit in one of the two legs cannot be absorbed by changing the corresponding outer vertex. Changing the middle vertex changes both bits together. Their difference survives.

Here is the construction, including limits of nonconstant diagrams. We use the coherent convention for partial marks. Over a marked generator the components of modifications must also be marked, as for the pseudo pullback. Comparisons supplied by the universal property have all components marked, even over unmarked generators.

## 2. The ambient strict Gray-enriched category

An object $X$ consists of a finite set of components $i$, each with a nonempty finite set $S_i$ of states and a finite vector space $G_i$ over $\mathbf F_2$. Allow zero spaces and the empty object. Write $S_X$ for the disjoint union of the state sets. A map $f:X\to Y$ has

* a function $\bar f$ on components,
* functions $f_i:S_i\to S_{\bar f i}$,
* linear maps $f_{*,i}:G_i\to G_{\bar f i}$.

Composition is componentwise. Write $fs$ for the image of a state.

Between $f,g$ there are 1-cells exactly when $\bar f=\bar g$. A 1-cell $a:f\to g$ assigns **arbitrary** labels $a(s)\in G_{\bar f i}$ for $s\in S_i$. Compose by addition. Between parallel 1-cells there is exactly one 2-cell, with only identities higher. Thus each hom is a strict 2-category. Mark a 1-cell when its label is constant on each component of its source object. Mark a 2-cell exactly when it is an identity. Mark all higher cells.

Prewhiskering by $h$ pulls a label back along the state function of $h$. Postwhiskering by $k$ applies $k_*$ at the relevant component. These actions commute and are strictly functorial. The directed interchanger is the unique 2-cell of the required type. For example, for $a:f\to g$ and $b:k\to l$ the sides have labels
$$
 k_*a(s)+b(gs),\qquad b(fs)+l_*a(s).
$$
The orientation selects the order of these sides. This defines the enriched composition. On the generators of the strict Gray product the vertex and edge formulas are the two whiskerings, and all 2-dimensional assignments are forced. All higher boundary equations hold by uniqueness at parallel 1-cells. Associativity and units agree on vertices and edges by the formulas and hence everywhere. In particular the free Gray tests of rule 1 interpret operations by their specified pastes and coherence comparisons by identities.

Whiskering by maps and pasting marked cells of a common top dimension preserve the marks. Marked 1-cells have strict inverses by negation, with identity laws, and the other marked cells are identities. This gives the required destructors. For the example of §1 take $G=\mathbf F_2$, $a$ the bit 1 at the unique point, $k=1_Y$, $l$ the zero action and $b$ the zero comparison. Both inputs are marked. The two displayed labels differ. This also shows why cancellability of the interchanger as an ordinary cell cannot prove the judgment used by the question.

## 3. Limits in the fragment

Fix any diagram of the specified kind. The following construction works for actual labels of its generators, with the indicated marking restriction. We spell out how to read the cone context before constructing the object.

### 3.1 Reading a cone one state at a time

At a component of the apex $W$, choose a tuple $i=(i_x)$ of components at the diagram vertices. Along $e:x\to y$ with map $F_e$, require $\bar F_e i_x=i_y$. Put
$$
 V_i=\prod_x G_{i_x},\qquad
 (d v)_e=v_y+(F_e)_*v_x .
$$
The group for an edge is the one at its target. Here and throughout, signs disappear in characteristic two. Write $M$ for the marked edges and $d_M$ for the corresponding rows.

At each state $s$ of this component a cone supplies vertex states $p_x(s)$ and edge labels $b_e(s)$. For $e\in M$ the label is constant over the component. In addition the vertex maps have linear parts, one per vertex per component. These are arbitrary. Indeed the existence of an edge cell requires agreement only of the component functions.

For a 2-generator the required cell is unique. If marked, its two boundary labels must agree. These tests use the vertex states and edge labels, never the linear parts of the vertex maps. For example a diagram 2-cell between paths is prewhiskered by the source vertex map, so its label is evaluated at the source state. An edge label transported along a suffix is acted on by the linear map of that suffix. Higher entries are forced identities since their parallel 2-faces already agree.

Two facts about this computation will be useful.

1. Along a path $p:x\to y$ the change due to replacing $b$ by $b+dv$ is $v_y+(F_p)_*v_x$, by cancellation at every intermediate vertex, also for the empty path. Thus this replacement with unchanged states preserves the marked 2-tests when the two paths have the same linear action. This includes every constant diagram. In $T_1$ there are no such tests. If $M$ is empty take $v=0$, so no condition on the paths is needed.
2. A modification has vertex labels $v_x(s)$ between maps with matching components. Its edge cell is forced and is an identity precisely if $b'_e=b_e+(dv)_e$. Thus a general modification requires these equations on $M$, and a componentwise marked one requires them on every edge and requires $v$ constant on each component. There are no further choices above edges. For parallel modifications a 2-cell is unique and marked componentwise exactly when their vertex labels agree.

### 3.2 The representing object

For each $i$ take a component for each orbit of the marked edge vector under addition of $\operatorname{im}d_M$. Choose one representative $c$ per orbit. Its states are all assignments of vertex states and edge labels having marked part exactly $c$ and passing the marked 2-tests, if present. Discard empty components. Its vector space is $\ker d_M$. The vertex projections use the indicated states and the coordinate projections on the kernel. The universal edge cells read the edge labels, constant on a component for a marked edge. Higher cells are forced. These definitions give a cone by §3.1.

For a map into this object the induced cone reads the states just described. For a 1-cell its vertex entries are its vector coordinates. On a marked edge the endpoint labels agree by choice of representative and the difference prescribed by the cell is zero by the kernel condition. Hence its edge comparison is an identity. This verifies formation of the image of a cell under the universal cone. All higher images exist by uniqueness.

For a cone on $W$, work separately on each component. Pick $v$ translating its marked labels to the chosen representative, using a fixed section of the linear image. Use the original vertex states and **all** translated labels $b+dv$ as its state function. This passes the tests by §3.1. Use the zero linear map into the kernel. The comparison back has constant vertex entries $v$ and identity edge entries by the translation formula. In particular the arbitrary linear parts of the original cone maps pose no problem for this comparison.

Now fix any two maps into the limit, without requiring them to be map lifts. A modification of their images forces matching vertex components and marked labels in the same orbit, hence the very same representative. Its vertex labels lie pointwise in $\ker d_M$. Use this function as the lift. It has exactly the prescribed ends. Its image agrees with the input, since the higher entries are forced. If the input is marked componentwise this function is constant per component, as required. At the next level every parallel pair has a unique 2-cell, and when the input is marked its vertex labels agree, so the lift is an identity. All higher levels are identities. In particular one can take identity comparisons for the positive-dimensional lifts.

Thus $\eta$ obtained by lifting the map comparison has precisely that image. The triangle holds. Precomposition of cones by a map pulls back the choices component by component, and the zero linear part stays zero. There is no assumption that taking the map lift and then acting on a positive-dimensional cell in the apex gives the prescribed-boundary lift on the nose.

### 3.3 Probe comparison

For unmarked $K$ the components of $C_KY$ are labellings of vertices by components of $Y$, constant along edges. Within such a component the states choose a state per vertex and a label per generating edge. The space of loops is the product of the vertex spaces. The distinction between states and components is essential for the universal edge cells to have variable labels.

In $C_\Delta C_\Theta Y$ this gives a rectangular array of vertex states, labels on the $\Theta$-edges at each $\Delta$-vertex and labels on the $\Delta$-edges at each $\Theta$-vertex. These are precisely the vertices and generating edges for $\Delta\otimes\Theta$. No higher generator contributes a choice. The group is the same product with the same indexing. Flattening and unflattening are strict inverses. This also covers globes and the empty products.

For clarity, the canonical action on a map of targets applies its state function at vertices and its linear part to edge labels and vertex groups. On a transformation take its labels at each vertex, with higher entries forced. These formulas commute with flattening, and give naturality in $Y$. If the action on maps is taken by the zero-linear-part $\Lambda$ instead, it has the same component and vertex-state functions. It is compared to the canonical one by the marked zero label. Directly, the naturality squares for flattening then commute up to the zero label as well, even if horizontal edge states differ. For a cell of targets both sides have exactly its vertex labels, since flattening acts by reindexing and the state functions agree at vertices. Thus the comparison there is an identity. Unit and composition pastes of zero labels are zero. Rule 4 does not require a strict equality identifying the chosen map lifts with the canonical linear actions.

## 4. Computing the comparison

Take $Y$ with one component, one state and $G=\mathbf F_2$. Every unmarked cotensor has one component. Each restriction defined by the specified map lift acts by zero on the vertex group. Write $B=C_{\Theta_0}Y$ and $H=G^{\operatorname{Vert}(\Theta_0)}$.

In the marked cospan the edge labels are a pair $(a,b)\in H^2$. The differential of §3.1 on these edges is
$$
 (v_1,v_0,v_2)\longmapsto(v_0,v_0).
$$
Every pair is possible and the orbit invariant $a+b$ identifies the components with $H$. If the overlap is nonempty the source of the proposed comparison has one component and the target has at least two. A derivable equivalence induces inverse functions on components, because a 1-cell requires equal component functions. **No map between these objects can be an equivalence.** This argument is independent of the chosen witness of commutativity.

For the suspension square the overlap has four vertices for every positive $j$, giving sixteen components. For the identity span of points there are two. Taking literal identity maps in the latter cospan would make the differential surjective. The marked comparison between the zero action and the identity is insufficient to justify that replacement in the fragment.

**Empty overlap, in full T too.** Every sphere into the empty limit admits a marked filler by the empty modification and rule 3. Form the inverse on the pseudo pullback by concatenating the two projected cones and applying $\Lambda$. In the composite on the union, restrict to the two summands and paste the map comparisons with rebracketings. The two marked comparisons concatenate, so their lift gives the first inverse law. In the composite on the pseudo pullback, lift these comparisons on each side with prescribed endpoints, fill the central comparison and the two edge squares in the empty limit by the empty fillers, then lift this marked modification. All these comparisons use map whiskerings and the map comparisons for restriction. There is no comparison of nonempty overlap data to clear.

## 5. Why this is not yet a countermodel of T

Here is a test that actually rules out extending this ambient example by just choosing different limit objects for the remaining diagrams. Use the same bit object $Y$. Take $X$ with one component, two states $0,1$ and group $\mathbf F_2$. Let $F,G:X\to Y$ act linearly by zero and identity respectively. There is a diagram 2-cell $a:F\Rightarrow G$ with $a(s)=s$. Mark both edges and the 2-generator in the index. At the point apex, with state $s$ at the source, the two edge labels must sum to $s$ by the marked 2-test. Take the pair $(0,s)$.

There is a componentwise marked modification between the cones at 0 and 1. Use vertex labels 1 at the source and 0 at the target. The edge differences are $(0,1)$ as required, and the 3-cell is forced. The map comparisons and prescribed-boundary lift would therefore put the two lifted points in the same component of any proposed limit. Its two marked universal edge labels must be constant there. Their sum forces the state of the universal source projection to be constant there as well.

This last observation alone does not rule out the two lifts, since their comparisons can change the source state.

Add two **unmarked** parallel edges from the same source to the same target, both acting by zero. Between them put a second **marked** 2-generator, again labelled by the function $s\mapsto s$. Use $(0,s)$ on this second pair too. The modification still exists, since its edge comparisons on the new pair are unrestricted and the 3-cell is forced. But any componentwise marked map comparison preserves the sum on this second pair, since the two rows of $d$ there are equal. Thus each lifted point must project to its original state. The first pair forces the two states equal and the second forces them different. This contradicts the existence of the limit.

Consequently this example excludes proofs using just the operations in the fragment, including the probe equivalence. It leaves open exactly the possibility of using general higher index marks to derive further comparisons. One cannot discard those rules merely because the square itself only mentions edge marks.

## 6. An exact additional rule for Q3

Order proposed rules by derivability of their term outputs over T, including the marks, in arbitrary parameter contexts. In this order there is a weakest sufficient **cone lifting schema**. Its strength is exact by the two implications below. This is a rule specific to the pushouts asked about. It does not establish minimality among independently motivated general rules on interchangers or among algorithms for checking a certificate.

Write $A=C_\Theta Y$, $P$ for the pseudo pullback, $u:A\to P$ for the specified comparison, and $R$ for the universal marked cospan cone of $P$. Write $a\sim b$ for a supplied marked 1-cell. Reverse and concatenate these by rule 3. For cospan cones use a supplied componentwise marked modification. One can equivalently work with a finite zigzag of these changes. The following schema uses only maps and one dimension of changes.

* Given a marked cospan cone $z$ at $W$, produce a map $f:W\to A$ and a marked change $R(uf)\sim z$.
* Given $f,g:W\to A$ and a marked change $R(uf)\sim R(ug)$, produce $f\sim g$.

The second output need not realize the input modification. There is no triangle or functoriality requirement on these new outputs. For a zigzag use successive lifts into $P$ with the map comparisons for intermediate cones. In particular the change includes the two edge squares. Merely identifying the two outside vertices loses the invariant of §4.

**Sufficiency.** Apply the first part to $R$ at $P$ to obtain $v:P\to A$. Insert the unit comparison with $R1_P$ and lift the change with prescribed endpoints to obtain $uv\sim 1_P$. Whisker by $u$ and rebracket to obtain $u(vu)\sim u1_A$. Apply $R$ and the second part to conclude $vu\sim 1_A$. The image under $R$ here has marked vertex components by whiskering and marked edge components by the coherent marking of the cospan. This uses no corresponding assertion about the unmarked cotensors.

**Necessity.** Given a derivable inverse $v$, take $f=v\Lambda(z)$. Whisker the counit by $\Lambda(z)$ and rebracket, apply $R$, and finish with the map comparison at $z$. For the second part lift the input change into $P$, postcompose with $v$, and paste with the unit at both ends. These are uniform term constructions. Thus every extension establishing the desired equivalences also derives the schema.

If index marks are read only at cone level with no condition on modifications, use $\Lambda(z)$ and $uf\sim\Lambda(z)$ in part one, and $uf\sim ug$ as input in part two. The same proof then uses no assertion about $R$ preserving marks. The countermodel of §§2–4 is for coherent edge marks.

**Soundness.** In the specified semantics and orientation, at each $W$ the map on mapping spaces is the comparison for
$$
 \operatorname{Map}(W\otimes\Theta,Y)
 \longrightarrow
 \operatorname{Map}(W\otimes\Theta_1,Y)
 \times^h_{\operatorname{Map}(W\otimes\Theta_0,Y)}
 \operatorname{Map}(W\otimes\Theta_2,Y).
$$
It is an equivalence by the assumed pushout and separate colimit preservation. In particular it induces a bijection on components. Alternatively choose the inverse equivalence provided by Yoneda and use the necessity construction. This gives the outputs with parameters, without a choice of representatives of individual connected components. Campion's suspension formula supplies the pushouts for Q2.

## 7. What remains

For Q1 the existence and detection clauses of §6 remain open in general in T. For Q2 detection now follows by lifting the change into the pseudo pullback, applying the left inverse and using its marked law at the two ends. Existence remains open in T. The extra diagrams in §5 are allowed by rule 2 exactly as written. A proof of nonderivability must interpret them as well. Conversely, an argument proving the comparison by treating the image of an arbitrary marked path under an **unmarked** universal cone as componentwise marked needs a derivation of that step or a substitute for it. The inverse destructors alone do not perform that marking in the fragment.

The companion `lax-cotensor-pushouts-marked-2026-12-22.md` gives a conditional positive proof using general mark propagation and the marked presentation theorem. `lax-cotensor-pushouts-2026-12-22-check.py` checks the finite linear calculations in §§3–5. The proof of the fragment model in unbounded dimension is by the formulas above.
