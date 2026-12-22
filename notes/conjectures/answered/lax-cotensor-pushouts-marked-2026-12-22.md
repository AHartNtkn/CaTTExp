# A sufficient strengthening by general marking rules

This companion to `lax-cotensor-pushouts-analysis-2026-12-22.md` gives a positive result on the other side of the question. It uses a presentation theorem as a mathematical input. It concerns the **strengthened** syntax, and does not assert that the extra mark judgments are admissible in T.

## 1. Hypotheses

Use exactly the marking assumptions of *Marked gluing I. Presenting the marked core*, §§1–4.

<https://github.com/AHartNtkn/CaTTExp/blob/b76a0d6b82bda64d03e43520f56755645ca27f56/notes/conjectures/answered/homotopy-canonicity-marked-gluing-presentation-2026-12-22.md>

In particular allow the following finite certificates in all the premises requiring marks, including rule 3.

* Mark a cell with a left and a right inverse candidate and marked cancellations to identities. Keep marked destructors on the resulting marks.
* Mark an operation if its top atoms are marked. In a positive-dimensional Gray tensor atom, one marked positive-dimensional factor suffices. In degree zero use composition of marked arrows.

The first rule is sound by the equivalence criterion in the homotopy category at the corresponding level. For the second, a marked factor extends across inversion of its globe generator. The resulting walking equivalence in degree $r$ contracts to the $(r-1)$-globe. Tensoring the contraction in the indicated slot preserves the equivalence. It sends the mixed generator to an identity, so that generator was an equivalence after inversion. Whiskering and pasting preserve the conclusion. These are uniform rules on individual cells and mention no limit objects.

Use the marked presentation result with its stated comparison hypotheses. The consequent argument needs the following precise features.

1. In each free parameter context the syntactic core has a realization $H$ enriched over **inductive** higher categories. Keep the given objects. The charts of the homs $H(W,Y)$ represent cells with prescribed literal faces up to relative paths. Marks represent equivalences and are reflected. In particular a path between represented points gives a marked term between those literal points.
2. The comparison respects the directed core operations with their boundaries, including the universal-cone image of a cell, which is a paste of those operations. For use with many faces one can use the strict unit of §4 of that result. Forgetting the non-core constructors leaves freely adjoined typed cells, since there are no equations computing those constructors. Treat each instantiated new head with its boundary as a generator, once per raw instance, in dependency order. The mark judgment adds no equations.
3. A finite loop-free Steiner presentation realizes its strict shape by successive weak globe attachments. This is the torsion-free pasting input of Campion, arXiv:2311.00200, Remark 1.5 and Theorems B and C. For the cylinder test one also needs the agreement of the globe tensor with the cell presentation. This follows by tensoring the attachment pushouts, since tensor preserves colimits, the globe products agree, and the globe product of a loop-free unital complex is again loop-free. For this last combinatorial input see *Loop-free Steiner tensor*, §§6.1 and 8.

<https://github.com/AHartNtkn/CaTTExp/blob/b76a0d6b82bda64d03e43520f56755645ca27f56/notes/conjectures/answered/loop-free-steiner-tensor-2026-12-14.md>

The argument uses only the object and path tests for the resulting spaces. In particular no conclusion about arbitrary enriched limits in arbitrary models is required.

## 2. The chart calculation

Fix $W$. Write $U(Z)$ for the space of objects and equivalences of $H(W,Z)$ and set
$$
 D(K)=\operatorname{Map}(K,H(W,Y)).
$$
Here the right side is a mapping **space**. In the directed core the universal cone evaluates to give
$$
 e_K:U(C_KY)\longrightarrow D(K).
$$
Indeed its legs are a $K$-diagram in $H(C_KY,Y)$. Compose on the left by the variable map out of $W$. A cell of parameter shape $D^n$ uses $D^n\otimes K$, with the parameter first. A marked parameter gives equivalences on all the top prisms by the factor clause. The same holds for the relative comparisons on prescribed faces.

**The induced functor on fundamental groupoids is an equivalence.** Here are the lifting details.

* A point on the right has a representative by a raw cone. In the successive attachment description choose representatives first at vertices. For each new disk transport its boundary along the identifications already chosen and use the prescribed-face chart for the remaining disk. This is an argument in the realized space. Formally the space of extensions is the homotopy fibre of restriction from the disk to its boundary at the chosen sphere. A path of spheres identifies these fibres. The attaching pastes have their specified images by the core comparison. Continue through the finite list. Now apply the map lift and its marked comparison.
* With endpoints fixed to the images of two maps, a path can be represented by a componentwise marked modification of those images. A path of diagrams is an equivalence of diagrams, so its Gray cylinder has equivalences on every interval prism. One description is to evaluate the walking equivalence times the diagram, using the map from the Gray product to the cartesian product. Conversely, a cylinder taking those prisms to equivalences factors through the localization that makes the transformation strong and its components invertible. This is the usual invertible-transfor test, in the orientation with parameter first. Apply the same attachment argument relative to the end diagrams, this time to the prisms. The chart reflects marks. The prescribed-boundary lift gives a marked path upstairs. Its comparison witnesses the desired relative path class.
* If two represented paths have the same class downstairs, take the relative homotopy between them. Use a 2-globe with those paths as parallel faces, with top invertible, in the space of diagrams. Represent the top prisms relative to the two given cylinders by the same argument. Rule 2 in dimension two and rule 3 give a marked 2-cell between the original paths. This proves faithfulness. The ordinary chart gives path representatives upstairs as well.

Here is the localization argument needed for those path tests. For a finite shape $K$ as above and a space $T$, $T\otimes K\simeq T\times K$ by colimits of points. Thus taking the core of the Gray hom with parameter first gives precisely $D(K)$. Inverting the top prism generators in $D^r\otimes K$ gives the tensor with the globe whose top is inverted. For a globe factor on the right, this is the strong Steiner case of *Lax functor invertibility*, Response 1, §§7–9, formula (1).

<https://github.com/AHartNtkn/CaTTExp/blob/b76a0d6b82bda64d03e43520f56755645ca27f56/notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md>

That statement uses coinductive completion. For this finite globe test one can equally compute both sides as finite-height categories. A target of height $d$ suffices for testing the localization against arbitrary targets by passing to the $d$-core, with $d$ the dimension of the product. Indeed both source and proposed localized source have height at most $d$, the latter by contraction of the inverted globe to a lower globe. Mapping from either factors through that core by adjunction, and the core detects equivalences of the tested cells. Finite-height targets and these finite shapes agree in the two conventions.

Now attach the generators of $K$ in dimension order. At each step the tensor of the attaching boundary maps into the part already built. Each of its top prisms goes to a paste of earlier top prisms with lower whiskers, since the tensor is functorial on the attaching paste. In detail, the Leibniz expansion for a composite in the right slot has one top product for each top factor and the remaining entries are lower faces. An identity gives an identity. Thus inversion on the old part already inverts these boundary images. Applying the mapping-space pushout test with the inversion conditions on both pieces gives the result for the next attachment. This argument includes the boundaries themselves by induction on dimension. It uses no claim about tensors of two arbitrary loop-free complexes.

For a restriction $r$ the square of evaluation and precomposition commutes up to the path given by its map comparison. In detail, that comparison is at the universal apex. Whisker with the variable parameter in the enriched realization. The mixed cells against the comparison are equivalences by the factor clause. This gives naturality on paths as well as at points. It is the step that fails for the zero linear actions in the fragment model.

## 3. Descent on components

For the marked cospan let $P$ be its limit. Evaluation gives a bijection
$$
 \pi_0 U(P)\ \longrightarrow\
 \pi_0\left(U(C_{\Theta_1}Y)\times^h_{U(C_{\Theta_0}Y)}
                  U(C_{\Theta_2}Y)\right).
$$
To see surjectivity represent the three points and the two paths to the middle point using the charts at literal ends. Lift the resulting cone. For injectivity represent the three paths and the two relative path homotopies in a change of cones with those ends. The squares are marked by reflection. Lift the modification. This uses exactly the pseudo marks.

Taking the fundamental groupoids of all three terms of a span of spaces suffices to compute components of its homotopy pullback. The objects are pairs with a joining path class, and changes are pairs of path classes making the square commute. Thus §2 identifies the right side with
$$
 \pi_0\left(D(\Theta_1)\times^h_{D(\Theta_0)}D(\Theta_2)\right).
$$
Under these identifications the specified comparison acts by restriction from $D(\Theta)$. Use the actual square witness induced by the shape pushout, with the same restriction comparisons used in §2. In the shape itself no choice of a nontrivial automorphism of the composite is needed. The shapes are gaunt. The pushout hypothesis now gives a bijection on components.

At $W=P$ take a preimage of the identity, use the chart, and extract the marked right inverse law. At $W=C_\Theta Y$ use injectivity after whiskering that law to extract the other law. All of this takes place with $Y$ a free parameter. Consequently the outputs are terms. No semantic selection for each closed value of $Y$ is involved.

This proves the comparison under the additional marking and presentation hypotheses. It explains why a proof using the marked presentation result unchanged does not establish the statement with just rule 3 of the prompt.
