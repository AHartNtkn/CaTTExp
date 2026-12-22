# R6 follow-up | The quotient map, decorated comparisons and pasting presentations

This is a follow-up to [§§6–8 of the R6 analysis](semistrict-surface-heads-r6-analysis-2026-12-22.md). I address two gaps in the [reduction as of 795adc98](https://github.com/AHartNtkn/CaTTExp/blob/795adc98/notes/conservativity-reduction.md). The two arguments are independent.

1. For the wide pure theory I obtain a stronger result than reflection of inhabitation, **conditional on the arity, model structure and chart resolution inputs specified below**. The canonical map to the free semistrict algebra is a weak equivalence. This gives contractible **decorated** comparisons, with a change-of-context operation that still works after evaluating a witness as a raw term. The key extra construction is the rank argument on one arrow with a prescribed family of points at its target.
2. For the restricted word proposal I give the union proof and a finite stabilization argument for common presentations around loops. There is also a short obstruction to the claimed exclusion of the scalar example by that proposal.

I do not infer an unconditional conservativity theorem for the whole signature from these results. The precise remaining compatibility is discussed below.

## 1. A relative version of the pure theorem

Use [AU, the part on separate composition cuts](https://github.com/AHartNtkn/CaTTExp/blob/795adc98/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md#part-au), with its **variable** rule, and write \(H\) for the raw theory. Use \(V_r\) as in AU §1, including the identity prescription, padding and changes of a generic type, with laws through output dimension \(r\). For distribution use the modified operad and charts of [WD](https://github.com/AHartNtkn/CaTTExp/blob/795adc98/notes/reviews/whisker-distribution-wide-2026-12-22.md) with the [correction for action on constants](https://github.com/AHartNtkn/CaTTExp/blob/795adc98/notes/archive/reviews/whisker-distribution-check-2026-12-22.md). Write \(V_\infty\) for the union of the presentations. These are auxiliary theories. Their equations include the required pure equations. Equality in them need not be the least R6 relation.

Let \(D\) be **any** finite raw pure computad, with its actual attaching terms. A mark on a variable may be forgotten here. No inverse or law generators are implicitly adjoined. Write \(V_rD\) for the algebra freely generated with these attachments interpreted in the new theory. The map of interest is the raw algebra map
\[
                     e_r:HD\longrightarrow U V_rD
\]
on the named generators. \(U\) denotes restriction of algebra structure.

**Claim under the inputs.** \(e_r\) is a raw weak equivalence for every finite \(r\), and so is \(e_\infty\).

The inputs are as follows.

* Use AU §§2, 5–8 for the raw model structure, left properness, globular arity comparison, frames, and the comparison of mapping complexes. In particular weak equivalences have the recursive essential-surjectivity test at all prescribed parallel pairs, all raw algebras are fibrant and the globe lifting test detects trivial fibrations. Use the rank presentation and the profilewise equivalence of planar operads \(K(L)\to O(L)\) of AU §§3–4, with \(K\) denoting AU's resolved operad.
* The chart input is the construction by extension over cells of AU §5. It must permit the path instructions for formal substitutions there, with the common constants, unit and graft prescriptions. For \(D_0\) this includes the chain resolution with its chart and face maps. The WD check is at construction level. I have not independently proved its topological resolution theorem. The result with distribution is relative to that input, even if pure **inhabitation** conservativity is taken as given.
* I use the simplicial algebra comparison of AU §6 and ordinary model category facts about diagrams of simplicial sets. The relative statements needed in the argument are proved below. In particular I do **not** assume a transferred model structure on all \(V_r\)-algebras, left properness of such a structure, or that a raw computad stays raw-cofibrant after quotienting.

### 1.1. The diagram needed for one step

Put \(Y=UV_{r-1}D\), \(B=UV_rD\), and \(f:Y\to B\) the canonical map. In constructions that use their additional operations retain the indicated structures. The data \(L\) through \(d=r-1\) are identical under this map. Indeed every new root equation has rank \(r\), its faces agree in the preceding theory, and a head of lower degree cannot take an argument of degree \(r\). This applies also with the fixed computad attachments. Thus both ends use **one** sort set and **one** pair of rank operads.

We will construct a span of arrows of simplicial raw algebras
\[
  (A_Y\to A_B)\ \xleftarrow{\,l\,}\ (S_Y\to S_B)\
           \xrightarrow{\,q\,}\ (N_Y\xrightarrow{\,g\,}N_B).
                                                        \tag{1}
\]
Here \(A\) is obtained from a raw right frame by holding the lower labels discrete. Its vertices are the given algebras. Write \(Z(0)\) for the vertices of a simplicial algebra \(Z\) in every globular degree. \(N\) carries the simplicial \(V_r\) operations. Each leg objectwise is a **relative matching trivial fibration** on globes. At dimension \(m\) this means a trivial Kan fibration to the fibre product of the target globe and the source sphere over the target sphere. Finally there is a map from the constant simplicial algebra \(B\) to \(S_B\), written \(b\), with
\[
        l b=\text{constant simplices},\qquad
        q b=s:B\longrightarrow N_B\quad\text{a }V_r\text{-map}.
                                                        \tag{2}
\]
The first map \(b\) need only be raw. The right-hand map \(s\) must respect the new operations. These requirements on the **target** of the arrow are the reason an arbitrary pair of spans will not do.

### 1.2. How the diagram proves the claim

Assume \(e_{r-1}\) is a weak equivalence. At vertices lift it through \(l_Y\) to \(i:HD\to S_Y(0)\) by lifting each generator at the prescribed boundary. The vertex maps of both legs in (1) are raw trivial fibrations by the globe test. Thus \(i\) and \(q_Y i\) are weak equivalences. Since \(N_Y(0)\) is a \(V_r\)-algebra, \(q_Y i\) extends uniquely along \(e_r\) to a \(V_r\)-map \(j:B\to N_Y(0)\). In particular \(j e_r\) is a weak equivalence. By (2) and two-out-of-three, \(s\) on vertices is a weak equivalence.

Write \(a:S_Y\to S_B\) for the middle arrow. The raw maps \(a i\) and \(b e_r\) out of \(HD\) have exactly the same left image. Connect them by a simplicial path of generator assignments in \(S_B\) **over the constant left assignment**. At each generator the ends and the entire path of its boundary are already prescribed. Lift against \(\partial\Delta^1\hookrightarrow\Delta^1\) using the relative matching trivial fibration \(l_B\). This induction works for an arbitrary compound attachment since its path is evaluated on the preceding generator paths by simplicial operations.

Project by \(q_B\). Freeness in \(V_r\) extends the resulting assignment to a map
\[
               B\longrightarrow (N_B^{\Delta^1})(0)
\]
with endpoints \(g j\) and \(s\), by uniqueness on generators. Each endpoint evaluation out of this path algebra is a raw trivial fibration. A globe lift asks for a path with a prescribed sphere path and one given endpoint, which is the vertex horn test for the matching fibration of \(N_B\). It follows by two-out-of-three that \(g j\) is a weak equivalence. Apply **two-out-of-six** to
\[
                   HD\xrightarrow{e_r}B\xrightarrow{j}N_Y(0)
                         \xrightarrow{g}N_B(0).
\]
This proves the induction starting at \(e_0=1\). In particular no argument here extends a homotopy out of \(B\) by assuming raw cofibrancy of \(B\).

For the union, a target cell at the images of two prescribed raw faces is already such a cell at a finite stage. Take a stage containing the expression and the finite proofs identifying its faces. The essential-surjectivity witness at those faces persists under the map to the union, since a raw homomorphism preserves a coinductive inverse diagram. Do this also at objects. The recursive weak equivalence test applies. No compactness of an infinite inverse diagram in the union is required.


## 2. Constructing (1) and (2)

### 2.1. Diagram and points conventions

All the site constructions below are for the fixed lower labelling \(L\), using formal substitutions in the indicated theory, as in AU §§5–7. A point family at the target means the discrete presheaf of actual \(B\)-tuples on that site mapping to the target presheaf. On the raw site use restriction. On the low site use just arities through \(r\). An arrow of presheaves equipped with this family is equivalently an object under the arrow \(\varnothing\to\mathrm{Tuples}(B)\).

Here are two useful details about such comparisons.

* A zigzag over a *replacement* \(P'\xrightarrow{\sim}P\) of a point family can be used under the actual \(P\), provided that at the two ends the maps from \(P'\) already factor in the indicated way through \(P\). Replace each structure map from \(P'\) functorially by a cofibration followed by a trivial fibration and push out the cofibration along \(P'\to P\). The pushout is equivalent to the object before pushout by left properness of simplicial presheaves. At the ends use the specified maps to the original objects, equivalences by two-out-of-three. This works also on a diagram site. Only spaces are being pushed out here.
* In passing from low arities to all arities along the skeleton functor, take the base change of the map to the low part in this same category under the point family. For a forward equivalence compose. For a backward equivalence factor the map to the old base as a trivial cofibration followed by an objectwise fibration and pull it back. The maps from the points to both entries agree over the old base. Right properness gives the comparison. In low degrees the maps to the specified low tuples remain equivalences.

### 2.2. Arity resolutions with sections on the target side

Use AU §5 with one change. In place of the strict Gray target of the cosimplicial resolution at \(P\) take
\[
                            U V_r(P).
\]
This is a functor on the \(V_r\)-site, including *all* high arities. The base is \(U V_{r-1}(P_{\le d})\) as before. The raw comparison source of AU §5 still maps by a weak equivalence to this target. Compose with the map to the free strict Gray algebra and apply AU §2 and two-out-of-three. This uses only globular sets \(P\), including their skeleta. The base extension in that comparison is unchanged.

Write \(X_Y\to X_B\) for the resulting mapping presheaves. They are objectwise Kan. At \(B\) there is now a strict point for each \(B\)-tuple. Compose the resolution augmentation with evaluation \(V_r(P)\to B\). This point is natural for all \(V_r\)-substitutions. It embeds the discrete tuples, since the levelwise trivial fibrations of the resolution onto the constant target are surjective on cells. The two-frame comparison on the raw site is under those points. On the common resolution both maps read the very same evaluation after augmentation, with constant simplices in the right frame. Raw right frames may be taken functorially on the arrow, using constant lower assignments. They have the matching fibrations of AU §5. More explicitly, first take the ordinary frames and then restrict the lower globes to the constant assignments and pull back on higher globes. Relative to that discrete base the same frame lifting tests apply.

Replace \(X_Y\to X_B\) by its mapping-path fibration, keeping the target and including the source by constant paths. This is natural on the labelled site. It preserves the low tuple equivalences. In particular the map between the two Kan spaces at each globe sort is now a fibration. We will use this to choose compatible operations on both ends.

### 2.3. Operations with a prescribed value on the point family

For the chart \(J\) write \(V\) for the product of its input spaces, \(X\) for its diagram space and \(E,M\) for AU's path object and cylinder
\[
 E=V^{\Delta^1}\times_{\mathrm{ev}_1,V}X,\qquad
 M=V\amalg_{E\times\{0\}}(E\times\Delta^1).
\]
At the target let \(I\subset V\) be the discrete input tuples of \(B\). Each gives a diagram point and constant paths, hence \(I\to E\), whose path start is the inclusion of \(I\). On the subspace \(I\times\Delta^1\subset M\) prescribe the **constant** strict output and its constant path. This agrees at time one with the required readout. The inclusion
\[
               E\times\{1\}\ \cup\ (I\times\Delta^1)
                        \ \longrightarrow\ M                         \tag{3}
\]
is a trivial cofibration. Indeed the cylinder on the discrete points is attached to the terminal copy by one end, hence its addition is a trivial cofibration. The terminal copy into \(M\) was a trivial cofibration already by the tuple equivalence. All maps of subspaces here are monomorphisms, including at time zero by the inclusion into \(V\).

Use (3) in the pushout-product test of AU §5 for each chart cell on the target. Face prescriptions agree on the added strip. On a graft the child gives the constant path at the strict output, on a subdivision it is the same \(V_r\)-evaluation, and a transmitted unit preserves the constant path. For an action on a constant in WD, both ends read \(1_{h\cdot a}\) by the corrected rule. For the source use the original inclusion, lifting into the fibration of output sorts over the map just chosen on the target. The terminal readouts commute by the map of presheaves. This produces a map of \(K(L)\)-algebras \(G_Y\to G_B\) and compatible path instructions. The discrete rank algebra \(C=B_r\) acts here as a subalgebra of \(G_B\) by restriction along \(K\to O\). Its operations and the paths at its tuple points are the prescribed ones. The proof on formal coefficients is unchanged, since no natural selection among factorizations of an actual coefficient was added.

### 2.4. Rectification under the given points

This is where freeness of the **target computad in its own theory** matters. The discrete \(O(L)\)-algebra \(C\) is free on the rank \(r\) declarations at their assigned lower sorts. All lower coefficients are already in \(L\), and higher declarations impose no equations on lower terms. This is the rank presentation of AU §3 applied after attachment. In particular \(C\) is cofibrant over \(O\). It need not be cofibrant over \(K\).

Write \(R\) for restriction of operad algebras and \(F\) for extension. Take \(C'\twoheadrightarrow RC\) cofibrant over \(K\). In the category of arrows of \(K\)-algebras replace \(G_Y\to G_B\) cofibrantly **under** \(\varnothing_K\to C'\), where \(\varnothing_K\) means the initial algebra. Use the projective structure. This base arrow is cofibrant and the replacement \(\widehat G\) is objectwise cofibrant. Apply \(F\) and fibrantly replace objectwise with the arrow retained, obtaining \(T_Y\to T_B\). The maps
\[
                   G\ \longleftarrow\ \widehat G\
                         \longrightarrow\ R T
\]
are objectwise equivalences under \(C'\) at the target by the operadic Quillen equivalence. Use a trivial fibration onto \(G\) for the first map so the middle sorts are Kan.

We need a strict \(C\to T_B\), with the comparison under \(C'\). The adjoint \(F C'\to C\) is a weak equivalence between cofibrants. Restriction on simplicial mapping spaces into \(T_B\) is therefore a weak equivalence. Choose a map \(C\to T_B\) and a path after restriction to the specified \(F C'\)-map. To implement the path in a zigzag of arrows take the cotensor of the whole arrow \(T\) by \(\Delta^1\), with the path as structure map at the target and the two endpoint evaluations. Adjunction now gives a zigzag under \(C'\) ending with the literal factorization through \(RC\).

We may require the discrete points to embed in the strict output sorts. For example replace \(T_B\) by its product with the chaotic simplicial algebra on the underlying sorted sets of the free \(O\)-algebra on the generators of \(C\) and an extra generator at every sort. In simplicial degree \(n\) the chaotic algebra takes \((n+1)\)-tuples, with coordinatewise operations. All sorts are nonempty contractible Kan complexes, and the named generator inclusion gives an embedding of \(C\) by freeness and the planar free-algebra formula. To keep the arrow use the same product at the source and the identity on this extra factor. Projection is an equivalence under \(C\). Denote the strict low arrow so obtained by \(T\) again.

Here is the check that this zigzag works **on the whole low site under the points**. Use AU §6's notation \(D_Z(Q,b)\) for maps from its functorial cofibrant resolution of the free formal top algebra into \(b^*Z\). The low point family is exactly \(D_{RC}\), since the codomain is discrete and the resolution has that free formal algebra as its component algebra. Thus \(D_{C'}\to D_{RC}\) is an objectwise equivalence by the mapping-space test. At \(X_B\) the enlargement by path lifts in AU §6 has a section on the point family, given by the formal augmentation and constant paths. Its image in \(D_{G_B}\) is precisely the map through \(D_{RC}\), by §2.3. On the strict end the comparison from the strict tuple presheaf to \(D_{RT_B}\) is precomposition by the formal augmentation. It likewise agrees on \(D_{RC}\). In between apply \(D\) to the zigzag under \(C'\). This gives the low-site comparison under \(D_{C'}\), with the two ends factoring as required. Apply §2.1 to return to the actual discrete points. This avoids a relative operad comparison over a possibly noncofibrant restricted algebra.


### 2.5. Higher arities and the simultaneous return

Apply §2.1 to the skeleton map as in AU §7. We now have a \(V_r\)-site arrow \(X_T\) with points at the target, mapping to the strict low tuples of \(T\), by equivalences at low arities. For each higher globe, in order, form the map to the sphere of the globes already constructed. Factor on the target side by a trivial cofibration then a fibration. On the source side factor to the pullback of the corresponding source sphere and the just constructed target globe over the target sphere. This gives an arrow \(N\) of globular spaces, with matching fibrations both objectwise and relative from source to target. The tuple equivalences from \(X_T\) follow objectwise by AU §7's homotopy limit argument.

For clarity about embedded points one can first factor the map from the discrete point presheaf into \(X_T\) as a monomorphism and an objectwise trivial fibration, retaining the composite to the strict low tuples. This replacement in the arrow category leaves all tuple equivalences intact. Thus in the new globes the points embed, at low ranks by §2.4 and above by the trivial cofibrations. On a higher arity the strict input tuples embed as well, by taking the limit over its generators.

Choose the higher operations with paths as in AU §7, using (3) at the target with the **whole matching tuple** for \(V\). Prescribe the strict tuple value of the head on the added strip. The boundary on this strip agrees by induction in formation order. At low ranks the paths of constant inputs are constant by pointwise evaluation. For higher heads the restriction of a diagram point along the generic argument substitution is exactly its strict substituted point. At the source use the relative matching fibration and the original inclusion. This constructs the arrow of simplicial \(V_r\)-algebras and the strict map \(s\) at the target.

On the raw site we have an equivalence zigzag under the discrete target points from \(A\) to the restriction of \(X_T\). Obtain a span of objectwise equivalences under these points. For example take fibrant models at the ends, represent the isomorphism by a map from a cofibrant replacement in the undercategory, and use trivial fibration replacements of the resulting span legs and pullbacks to recover the original ends. In the last instruction one can factor the joint map to the product by a trivial cofibration followed by a fibration and pull back along the product of the two endpoint replacements. Products preserve weak equivalences of spaces, so right properness applies. Write \(Z\) for the middle. On globes factor its joint map in order to give \(S_m\), with joint matching target
\[
       S(\partial D_m)\times_{(A\times N)(\partial D_m)}(A\times N)_m.
\]
Do this at the target of the arrow first and then relatively at the source as above. Each separate projection is a matching fibration by the other endpoint's matching fibration. It is a relative matching equivalence by induction on spheres and the absolute globe equivalences. This is the matching trivial fibration assertion of (1). The tuple maps out of \(Z\) are equivalences by the same finite limit calculation. Target points embed since projection onto \(A_B\) gives the actual constant tuples.

Finally choose the raw operations into the joint matching fibration, with the two prescribed projections. At the target again use (3), prescribing the given point of \(Z\) read on the output globe and then mapped to \(S_B\), with constant path. Its projections are exactly the two required operations on the points, and its boundary agrees by formation induction. At the source lift relatively. This gives \(b\) as a raw homomorphism and completes (1)–(2).

**Why the extra work is needed.** The ordinary return theorem provides some right interpretation of the generators that sees the raw homotopy type. It does not imply that the *canonical quotient map* sees that homotopy type. The comparison of the two generator assignments in §1.2 uses both the arrow and the strict points. Without the latter one knows that \(j e_r\) is an equivalence and has no second composite for two-out-of-six.

## 3. What this gives for comparisons

### 3.1. Reindexing after projection

Let \(J\) be a finite raw pure computad used as a testing shape. For example use a disk, a sphere, or a telescope of related cells. In the raw model category take homotopy function complexes, with a functorial frame and actual maps as vertices. Write
\[
     A_D(J)=\operatorname{Map}(HJ,HD),\qquad
     Q_D(J)=\operatorname{Map}(HJ,UV_\infty D).
\]
Here one uses the ordinary frame allowing all dimensions to move. These are Kan spaces. The natural map \(A_D(J)\to Q_D(J)\) is a weak equivalence by §1 and cofibrancy of \(HJ\). The same holds in the **relative** version
\[
       A_D(J)\ \longrightarrow\
       A_D(I)\times_{Q_D(I)}Q_D(J)                                  \tag{4}
\]
for a subcomputad \(I\hookrightarrow J\) obtained by omitting successive attachments. Indeed both restrictions are Kan fibrations, the projection of the pullback to \(Q_D(J)\) is an equivalence by right properness, and two-out-of-three applies. This includes holding a whole sphere fixed. More particularly the map of strict fibres over a fixed source boundary assignment and its image is an equivalence by homotopy pullback invariance.

For each **fixed** target point take the homotopy fibre using paths ending at that point. This is a contractible Kan complex. A vertex consists of a raw tuple and a path identifying its quotient with the specified value. For a fixed boundary take paths in the fixed-boundary fibre. A raw tuple with exactly the prescribed quotient has the constant decoration. Two such configurations can be joined, and every prescribed boundary of joins can be filled. In the path model a join consists of a raw path and a square downstairs with the prescribed sides. Iteration retains the squares, cubes and higher data. The assertion follows by lifting simplicial boundaries against the map of the contractible Kan complex to a point. For a nonconstant fixed base path with endpoints lifted, use the mapping-path fibration replacement of the equivalence. This is a trivial fibration, so lifts with prescribed boundary also form a contractible space.

Now take a **raw substitution** \(HD\to HE\), including a map to a context with compound attachments. It extends to a strict substitution on the free \(V_\infty\)-algebras. The square on the two mapping spaces commutes on the nose by freeness and functoriality. Hence the tuple, its path and all its joins reindex together, even when the tuple used at \(E\) is literally the raw projection picked at \(D\) followed by substitution. Precomposition in \(J\) by a raw map works too. This includes evaluation by a raw coherence at a tuple of arguments via its generic arity map. Identity and composite substitutions act by identity and composite maps. This is the issue that the two unrelated spans in the earlier §6.3 did not address.

The same construction handles a finite zigzag of changes of **whole pure computads** with identified semistrict presentations. Suppose their generator lists agree and each successive attachment becomes the same expression in the preceding quotient, so that the free quotients identify with a common \(V\). In raw algebras over \(UV\) factor each \(HD_i\to UV\) as a trivial cofibration followed by a fibration. By §1 the latter is trivial. The pullback of any finite set of these replacements projects to each by a trivial fibration. Equivalently each \(HD_i\) is terminal up to equivalence in the derived slice over \(UV\). All derived mapping spaces between these objects in that slice are contractible. Concretely for \(HD_i\to HD_j\) a point is a raw substitution and a homotopy from its composite to the specified quotient map, computed as above at \(J=D_i\). It has a homotopy inverse in the slice and any two such **decorated** maps are joined there. This supplies the pure comparison of index presentations for U1 and U2 before applying any shape functor. For a change required to fix a previous subcomputad use (4) or the fixed-boundary version at each attachment.

### 3.2. Reading paths and marks

In the path interpretation of the raw model structure, edges between terms with fixed boundaries can be read as invertible comparisons, and higher faces as comparisons relative to their boundaries. Equivalently use the globe cylinder models for the homotopy function complexes. The interpretation uses the cylinder comparison of [the compound-face argument](https://github.com/AHartNtkn/CaTTExp/blob/795adc98/notes/reviews/brep-compound-faces-2026-12-22.md). A change of model for these spaces must carry the decorating homotopies along. One can also keep the homotopy fibres as spaces until selecting a finite diagram of representatives.

The raw projections of coinductively invertible cells over a finite unmarked computad have finite evidence by the size argument in [§6.2](semistrict-surface-heads-r6-analysis-2026-12-22.md). The argument there only needs an inverse diagram in the free raw algebra after projection. Forgetting input marks when constructing the pure comparisons is safe in that direction. Restoring them preserves the evidence. In the full signature the constant FULL argument turns it into a literal mark. This observation does not declare an arbitrary equivalence in a presentation with formally adjoined inverses to be a pure coherence.

**Scope.** This is a homotopy-fibre version of the desired coherence statement. It does not prove that \(e_\infty\) is a trivial fibration. For instance, the square attached to a comparison need not be constant. Erasing the square and asserting that the raw comparison has literally the identity label would require another argument. Nor may one transport an arbitrary unlabelled loop as though it had that square. The self-braiding test in R6 is precisely a case in which such a square cannot be inferred from a strict Gray image.


### 3.3. A version of step (A) that follows formally

Here is one way to mix the decorations with actions without declaring every action between abstract variables to be a trivial comparison.

Suppose first that the abstract variables have a common pure telescope \(D\). Take a contractible space \(K\) of choices of the head arguments and their higher changes. Assume given a coherent map from \(K\) to the space of \(D\)-assignments in the ambient term algebra \(M\), with the specified action paths. The map must include compatibility on the shared boundary variables. This is exactly the data supplied by coherent actions for a compatible diagram of arguments with fixed abstract telescope. For a pure expression or tuple represented by \(HJ\to HD\) with specified quotient \(v\), use the evaluation
\[
     K\times\operatorname{hofib}_{v}\big(A_D(J)\to Q_D(J)\big)
             \ \longrightarrow\ \operatorname{Map}(HJ,M).
\]
This is composition of derived maps. One can take the coherent nerve of a simplicial localization to compute it. The source is contractible. A pure change is a path in the second factor, an action is a path in the first, and a square interchanging them is their product square. Fixing a common boundary uses the relative version (4) and a relative family of assignments. A pair of composable changes and their composite can be joined in the source with their prescribed edges. The same holds on every sphere. This statement is about diagrams **with their lifts**. It does not assert contractibility of their set-theoretic image in \(M\).

There is a useful extension when the telescope varies but all the quotients identify with a common \(V\) as in §3.1. Let \(\mathcal I\) be the full derived subcategory of the raw slice over \(UV\) on these quotient maps. It is equivalent to a point if nonempty, since all its objects are equivalent to the terminal object. For \(v:HJ\to UV\) use the spaces
\[
                     \operatorname{Map}_{/UV}(v,e_i)
\]
over \(\mathcal I\). Their homotopy colimit is contractible, since the diagram maps objectwise by equivalences to the constant point. A coherent assignment of the varying telescopes in \(M\), including compatibility with the chosen changes, gives an evaluation out of this homotopy colimit by composition. In detail such an assignment is a cocone on the domains of the \(e_i\) with vertex \(M\). Given \(a:e_i\to e_j\), its triangle identifies evaluation at \(i\) with evaluation at \(j\) after \(a\). Higher cocone cells give the higher simplices of the evaluation. The same proof works over a contractible space of choices mapping into \(\mathcal I\).

For one elementary change of presentation, transporting an assignment is legitimate because \(a\) is a weak equivalence of raw algebras. Precomposition into a fibrant \(M\) is an equivalence of derived mapping spaces. Its homotopy fibre over the given assignment, keeping the comparison to that assignment, is contractible. The restriction of this assertion to a specified previous subassignment uses the square of restriction fibrations and homotopy pullback invariance. With two **prescribed** end assignments one still needs the comparison from the action. Contractibility with one free end does not imply that all comparisons with two prescribed ends agree.

This handles coherent head changes over these abstract telescopes, including diagrams with no free end for which the actions supply the cocone. A fresh independent marked variable for every edge would omit precisely this condition. In using the assertion with actual terms, one must use the marked comparison interpretation for the action data. In particular one cannot infer the mark of an arbitrary ambient algebra path merely from the pure finite-size argument.

## 4. An independent check on the restricted proposal

I use the definitions (P), (ii-P), (S) of [§5′ of the reduction](https://github.com/AHartNtkn/CaTTExp/blob/4fb3f8d9/notes/conservativity-reduction.md). For a word presentation trim the context to the support of the word including its type. An arbitrary ambient pasting context could contain unused variables, so uniqueness is only asserted after trimming. Use distinct constructors for the prescribed binary products, mixed whiskerings and identities, before any conversion. Implicit boundary arguments of a constructor are determined by typing. A cut at an atom or a subtree uses a disk with variable faces.

### 4.1. Union of prefixes

For a fixed written word \(w\), encode a prefix by the set of exposed constructor addresses. The empty set denotes a variable for the whole word. Write \(b_j^\epsilon\) for the induced prefix of its raw \(j\)-face, where \(\epsilon\) is either sign. Extend this notation to \(j\) at or above the dimension of the term by leaving the prefix unchanged. The essential assertion is
\[
             b_j^\epsilon(P\cup Q)=
                    b_j^\epsilon(P)\cup b_j^\epsilon(Q).              \tag{5}
\]
Here prefixes of the face live at addresses of the *face expression*. They need not retain the original addresses in \(w\).

To prove (5), at a cut variable the face prefix is empty. If either prefix is empty the formula follows immediately. For an exposed identity and a proper face drop the root and take the indicated face of the argument, keeping the entire argument when its dimension is reached. For an exposed product at \(k\) and \(j\le k\) go to the source child for minus and the target child for plus and take the indicated face there. At \(j<k\) globularity identifies the two choices whenever the seam condition holds. For \(j>k\) retain the product with its face constructor, taking the two child face prefixes separately. A shorter operand of a mixed whiskering is retained as soon as its dimension is reached. These are the literal face formulas for the binary operations. In each case the result follows by induction on the child addresses. One can use the indicated deterministic choice below the cut before testing any seam, so this proof does not presuppose typability of the union.

At a product exposed in both prefixes the two induced seam prefixes agree separately for each prefix. They agree for the union by (5). If only one exposes that product, the other contributes nothing inside it. Thus the union passes all seam tests. For sufficiency of the tests, build the support by taking disks at cuts, leaving the support unchanged at an identity, and gluing along the identified truncations at a product. This is the ordinary tree composition at that cut, including a truncation already equal to an entire lower-dimensional support. The two face prefixes identify their supports, by the same recursion. The common seam labelling agrees because it is read off the identical raw seam term. Necessity follows because the first difference of two prefixes of the same seam would equate a variable to a constructor.

For uniqueness, the recursively built globular support maps to the given presentation by evaluation on its variable slots. Every globular map between pasting trees is injective. It preserves the strict order generated by \(s x<x<t x\), total on the domain and irreflexive on the codomain. Its image here is the trimmed support. This also proves that the glued positions give the required word substitutions under refinement. In particular an occurrence that is also a face of another occurrence gets the value prescribed by that face, by the seam tests. This proves the positional common-refinement assertion on trimmed presentations.

### 4.2. Closing a loop without counting duplicated occurrences

Consider whole (P)-edges that remain edges under word substitution on their arity. Require full support on both ends after trimming. This holds for the A, U and \(D_0\) instances in question. Units remove only the degeneracy on an already present face, and distribution repeats a factor on a common face. For a finite path refine its current final presentation and the next edge's initial presentation by union, substituting back throughout the path. This gives a single support for the path. For a loop it need not yet present the same generic word at both ends.

Let \(P,Q\) be the endpoint prefixes of the **same ambient word**. If unequal, choose an endpoint missing some address of the other. Refine its presentation to \(P\cup Q\), and apply the resulting single substitution to the **entire loop**, including the other endpoint. Both endpoint prefixes can only grow. The chosen one grows strictly. Consequently
\[
                    2\,\#\{\text{constructors of }w\}-|P|-|Q|
\]
strictly decreases. At termination the two endpoint prefixes agree. By uniqueness on trimmed support they differ at most by an automorphism of the common tree, which is the identity by its strict total order. Hence the generic endpoints agree literally.

For two paths use one followed by the reverse of the other. For a finite connected graph first use a spanning tree, attaching an edge with both endpoints already present by matching one endpoint. At each vertex there can now be several presentations. As above refine one offending occurrence at a time and sum the missing addresses over all incident occurrences. The same finite descent gives simultaneous agreement. This proves the positional assertion even for repeated values and distribution. It does not count a duplicated whisker as two independent occurrences.

For raw-parallel whole steps carrying their generic identity-image comparisons, one can now join parallel composites over the common tree by the variable-form rule and substitute. Retain the presentation with each such comparison. This is a result about the word edges meeting the stated hypotheses. Changing a non-word root by (ii-P), a general moving face, or cutting through a cylinder is not justified by (5).

### 4.3. A simultaneous substitution missed in the proposed exclusion

The [independent restricted-relation check, V1–V2](https://github.com/AHartNtkn/CaTTExp/blob/82224143/notes/reviews/conservativity-restricted-relation-check-2026-12-22.md) reached the same obstruction and was merged during this work. The following gives the explicit raw test and its scope.

Write \(u=1_f\), \(d=u*_1 u\) and \(\alpha,\beta:u\to u\). Put
\[
      A=\alpha\mathbin{\triangleright}u,\qquad
      B=u\mathbin{\triangleleft}\beta .
\]
Both are \(d\to d\). Take the pasting context of two vertically composable 3-cells \(a:p\to q,\ b:q\to r\), and the word \(a*_2 b\). Here are two **raw** substitutions (all three 2-cell variables have common 1-poles \(f,f\) after substitution).

| variable | first | second | component equality |
|---|---|---|---|
| \(p,q,r\) | \(d\) | \(u\) | U at the 2-cell |
| \(a\) | \(A\) | \(\alpha\) | right whisker unit |
| \(b\) | \(B\) | \(\beta\) | left whisker unit |
| lower poles | same | same | reflexivity |

Each unit equality is a (P) instance on its own disk, with the two whisker laws in the **wide** sense. Therefore a single (S) instance gives
\[
                  A *_2 B\ \approx_r\ \alpha *_2\beta.                \tag{6}
\]
The shared \(q\) has exactly one value in each substitution. Changing just one factor would indeed fail, as observed by [the second check, §1.1](https://github.com/AHartNtkn/CaTTExp/blob/4fb3f8d9/notes/reviews/conservativity-reduction-rewrite-and-5prime-check-2026-12-22.md). The rule tests the two complete tuples, with no condition on a hybrid. If one restricts (P) to literally parallel instances, the two whisker unit steps used here already drop out. That is a change to the wide proposal.

In particular [the new R₂ Step 1 at 9d6fff13](https://github.com/AHartNtkn/CaTTExp/blob/9d6fff13/notes/conservativity-reduction.md) cannot keep the other child and shared disk fixed. The two intermediate expressions \(A*_2\beta\) and \(\alpha*_2 B\) are both ill typed. There are no changing head atoms at all in this example. Replacing the simultaneous cylinder by steps on atoms with reflexive shared disks has not been justified. This refutes the stated exclusion and that proof step. It does **not** show that the surface admits an exchange, that the two orders of \(\alpha,\beta\) are identified, or that conservativity fails.

The companion [raw test](semistrict-surface-heads-r6-followup-2026-12-22.ktt) checks both complete pairs and both failed hybrids. Its last declarations exhibit the distinct right and left unitors of the shared face and a comparison between them. The existence of that comparison is useful for a simultaneous cylinder construction. It does not make the two raw face terms definitionally equal.


## 5. Index changes and computed shapes

### 5.1. Getting the variable fillers as well as the substitution

The slice argument of §3.1 by itself returns a substitution and a homotopy **downstairs**. For [the weak identities of §4.8](https://github.com/AHartNtkn/CaTTExp/blob/4fb3f8d9/notes/r222-full-kernel.md) we want more. Here is how to insist on the variable fillers upstairs.

Let \(D_i,D_j\) be two pure presentations with identified quotient \(V\), generator by generator. Work in \(HD_j\) with comparison map \(e_j\). A partial assignment of the first presentation into the second carries a path from its projected tuple to the standard tuple in \(UV\) on the preceding declarations. Start with the empty assignment. At the next generator \(t\) the following data are fixed.

* \(b_0\) is the image of the attaching sphere of \(t\) under the partial assignment.
* \(b_1\) is the actual attaching sphere of \(t'\) in \(D_j\).
* There is a path \(\lambda:e_j b_0\leadsto e_j b_1\) obtained by evaluating the preceding decoration on the first attaching sphere. The common quotient identifies its endpoint with the second attaching sphere.

Apply §3.1 with test sphere to obtain a path \(c:b_0\leadsto b_1\) and a homotopy \(e_j c\simeq\lambda\) relative to the ends. Indeed the map on path spaces with these ends is an equivalence, by the endpoint fibrations of Kan complexes. Its homotopy fibre over \(\lambda\) is contractible. Lift \(c\) in the disk-to-sphere restriction of the raw frame with **prescribed last endpoint** \(t'\). This is a vertex horn lift. The space of these lifts is contractible by the simplicial fibration axiom. Its first endpoint is the new value of \(t\), and the path is its variable filler. The new value has the required literal sphere.

For the decoration project the lifted disk path and move its boundary from \(e_j c\) to \(\lambda\) using the chosen homotopy. This is a lift in the target disk-to-sphere fibration with the two endpoint disks fixed. The inclusion of the bottom and vertical sides of the square into the square is a trivial cofibration, so again the space of lifts is contractible. The resulting top edge now glues to the previous decoration **exactly**. In taking this pullback use the frame's literal evaluation of the first attaching map. Mapping the free extension to a frame is the pullback of the preceding assignments and the disk over that sphere.

All three operations are relative. A parameter simplex with a lift on its boundary uses the pushout-product of that boundary inclusion with the indicated trivial cofibration, or a mapping-path replacement of the path-space equivalence in the first operation. Thus the space of the entire recursive record is contractible by finite induction. One can keep a specified common initial segment constant. In particular two choices, with their fillers, are joined with all higher choices. This is stronger than picking an inverse separately for each change.

Composition is compatible with the record. For \(i\to j\to k\) apply the second raw substitution to the first sphere and disk paths, then append the second paths. In the quotient insert the homotopy of the second substitution evaluated on the first assignment. Its naturality square on the first path identifies the two orders of this insertion. This is composition of maps and homotopies in the derived slice. Equivalently paste the decorated prisms on a subdivided interval and fill the composition horns, keeping the boundary prisms already chosen. The space of ways to replace a string by a single edge **with its composition simplex** is contractible by the spine inclusion into a simplex. This gives the composite record, and contraction above compares it to the chosen direct record. At \(i=j\) the identity assignment with constant paths is available. When read in a cylinder model the constant path uses weak reflexivity.

Only raw pure terms are required in the projected assignment. The path version with variable last end corresponds to taking the lid and filler together. A transported marked variable has evidence by conjugation by the boundary equivalences. In the full signature the mark can be recovered as in §3.2 without inserting a destructor into the pure index expression. This does not establish a syntactic equation saying the lid term is itself approximately the variable.

### 5.2. A target for transported shape comparisons

Here is a useful distinction concerning row C. Suppose \(F\) is one of the pure shape constructions, on a family of indices as in §5.1. Use the supplied-change action for \(F\) on this family, including modifications and higher compositions, as in [§7 of the R6 analysis](semistrict-surface-heads-r6-analysis-2026-12-22.md). In this paragraph the needed input is that the action gives a coherent diagram of equivalences of the raw shapes on the groupoid of decorated changes. For a relative construction take the diagram over the relevant faces. This hypothesis concerns **changes with fillers**. It is stronger than knowing that the output shapes at the two ends happen to be equivalent.

Choose a reference index \(0\) and decorated changes \(u_i:i\to 0\) coherently, using §5.1. The category consisting of the presentations and these changes has contractible mapping spaces and every arrow is an equivalence, so the choices and their higher triangles can be made simultaneously. Set
\[
       W=U V_\infty(FD_0),\qquad
       r_i:H(FD_i)\xrightarrow{F(u_i)}H(FD_0)
                                    \xrightarrow{e_{FD_0}}W.            \tag{7}
\]
For this formula the shapes are finite pure computads, with marks forgotten for the raw calculation. For an instantiated shape with impure parameters use the pure generic shape before instantiation. Apply the construction only where the indicated shape maps are raw equivalences. Each \(r_i\) is a weak equivalence. For a decorated change \(a:i\to j\), the triangle \(u_j a\simeq u_i\) gives the triangle \(r_j F(a)\simeq r_i\) with all its higher compatibilities. Thus changes coming through the given action can be carried in the slice over \(W\).

Ordinary semistrict equalities **within** \(FD_i\) are also respected. Indeed for a raw representative of \(F(u_i)\) one has
\[
             r_i=U V_\infty(F(u_i))\,e_{FD_i}
\]
by naturality of the free quotient. No recursion on the formal witness of the earlier §6.3 is used. The recursion on pure terms is applied to an actual raw substitution. In particular a comparison obtained by applying the shape action to an index modification is compared to another such comparison by applying it to the next modification. The relative calculation (4) works with \(r_i\) in place of \(e_i\). This handles the two kinds of comparison when kept with their specified paths in \(W\).

### 5.3. Exact remaining test for mixing these operations

Suppose a raw tuple \(x\) on one side goes to \(y\) on the other by a computed change, with chosen output path \(p\) between their readouts in \(W\). Suppose an independent word conversion or identification of head outputs also compares their readouts, with path \(q\). To compare the two lifts by (4) one must give a homotopy
\[
                              p\simeq q\quad\text{relative to the ends}
\]
in the appropriate tuple space of \(W\), and similarly on prescribed higher spheres. When \(q\) is constant this asks for a specific null-homotopy. The slice construction supplies it for a diagram of changes whose compatibility triangle was already supplied at the index. Equality of endpoints in \(W\) alone does not supply it. This issue also occurs for a body evaluated at a model when the two evaluations use different presentations of the computed output telescope.

For example the restriction substitution sends \(p_t\) to \(P(u_i(t))\). A termwise identification of the legs in a congruence proof may instead start with the named leg of the reference shape and transport its type. The fact that \(\Pi\) has a specified Gray image gives no literal equality of these two expressions in \(V_\infty\). If another route identifies them, one must compare the two routes with that boundary. Treating the entire output shape as a word in the original legs omits the chosen coherence heads in \(\Pi\). The same problem for transfors must be settled relative to their prescribed faces. For descent the compatibility must include the single boundary identification over the walking cell.

**A case of the test that does close.** Suppose the two paths and their entire specified boundary already come from one generic pure computad \(G\) for which \(HG\to U\mathfrak F(G)\) is a weak equivalence and the strict Gray target has discrete cores at the tested boundaries. Assume their images there are the same constant comparison. Then \(UV_\infty G\to U\mathfrak F(G)\) is a weak equivalence by §1 and two-out-of-three. Its map on the relevant fixed-boundary tuple spaces is an equivalence by (4)'s pullback argument. The fibre of paths with those ends, over the given constant comparison, is contractible. This gives the needed homotopy and all joins at \(G\). Push the **whole** result along any substitution using §3.1. The receiving context may have loops or identity boundaries. For instance this applies on the generic pasting arities of AU §2, and to generic cone calculations wherever the corresponding cone comparison theorem supplies the same hypotheses. The point is to check the two paths together before substitution. If just the endpoints start agreeing after substitution, this proof has no generic sphere to fill.

Consequently the results above give a substitution-stable decorated comparison for the pure part, a construction of the variable fillers, and a way to carry coherent action diagrams. They do **not** yet prove that every mixed identification forced by the concrete binder rules admits those decorations consistently. A complete proof for R6 Q2 would still have to establish that assertion for the actual computed shapes and head assignments, or bypass it. No counterexample to Q2 follows from (6).

## 6. Verification scope

Run the following from the repository root with the native checker on the path.

~~~sh
kcheck notes/conjectures/answered/semistrict-surface-heads-r6-followup-2026-12-22.ktt
~~~

The 21 items check raw formation, both simultaneous tuples, rejection of the mismatched argument pairs, and the seam comparisons. The rank, homotopy and refinement arguments are paper arguments. In particular this file supplies no machine test of the operadic inputs or of conversion.
