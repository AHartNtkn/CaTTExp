# Which descent gives a total object?

Question 3 has an affirmative answer with full lax descent on the indicated maps. There is a short proof for arbitrary shapes. There is also a false version, even on one edge, if “lax” means the directed Gray cocone and one imports descent for **distinguished** functors to justify the total-object claim. The distinction concerns the universal property of maps *out* of a total object.

## 1. A precise statement and proof

Let $J$ be the external indexing shape, for example the free category of the appropriate height on a finite polygraph. Let $S$ be its internal realization. The precise freeness needed is
$$
 S=\operatorname{laxcolim}_J 1.
 \tag{1}
$$
This follows from freeness if that means that maps out of $S$ are coherent $J$-diagrams of points, with the same parameter and cell convention as the constant-point cocones. Indeed that is the representing property on the right. A free object on a polygraph in the enriching category, an object of the enriched category, and a diagram in that category have different types. The listed limits alone do not specify such realizations. In particular a bare 3-category cannot be assumed to contain free objects of unbounded dimension.

Use the cocone direction in which an arrow $f:i\to j$ gives $c_i\to c_j\gamma(f)$. The following are the parts of descent needed at (1).

1. Over the point, families are objects. A coherent diagram $\gamma$ gives descent data over the constant point with these objects and these transports, including its higher cells. These data glue to a CF-L family $P\to S$, with the stated restriction equivalence. Use functorial gluing or an inverse to a descent equivalence for naturality. Constant data at $Z$ correspond to $S\times Z\to S$.
2. In the descent hom **from these data to constant data at $Z$**, maps are the families of maps $c_i:\gamma(i)\to Z$ with the indicated comparison cells along the arrows, and exactly the higher cells of the lax cocone, naturally in $Z$. Restriction gives an equivalence from the hom of maps over $S$ into $S\times Z$. The latter must admit all pairs $(p,u)$ for $u:P\to Z$, with their cells. Equivalently, if a restricted map theory is used, its forgetful map on this hom must give the full mapping object $\mathcal G(P,Z)$.

In the literal formal setting, with the normalized or homotopy conventions of the first analysis, families over the point and product projections have the indicated CF-L structures. For the point use identity lifts and the square filler as the counit naturality. For the product lift by $(f,1)$, applying the identity comparison in the first factor and the point construction in the second. For full descent with arbitrary total-space maps and lax comparisons on unmarked arrows, item 2 is exactly the hom part at a constant target. At a vertex the target fibre is $Z$, at an arrow its transport is $1_Z$ so the comparison is $c_i\to c_j\gamma(f)$, and at a higher generator substituting the constant transport into the descent cell gives the same boundary as the cocone cell. This last identification presupposes the *same* cylinder convention for descent and cocones.

Now, naturally in $Z$,
$$
 \mathcal G(P,Z)
 \simeq \operatorname{Map}_{/S}(P,S\times Z)
 \simeq \operatorname{Desc}_J(\gamma,\Delta Z)
 \simeq \operatorname{Cocone}_{\rm lax}(\gamma,Z).
 \tag{2}
$$
The first map pairs with the projection, the second restricts, and the third reads the cells just listed. A map of cocones and its higher comparisons are treated by the same equivalences. Use mapping spaces if that is the colimit convention, enriched homs if the colimit is enriched. This proves existence of the colimit and identifies it with $P$. The universal cocone corresponds to $1_P$. Its projection to $S$ is the constant-point cocone on the base with the fibre variables forgotten. This follows by taking $u=p$ in (2), so the identification is over the claimed base. The fibres and transports come from item 1. For an arrow of diagrams the induced map on glued families commutes with restriction. Thus precomposition in (2) is the corresponding map on cocones, proving naturality by Yoneda, with the same variance for higher cells. Nothing in the proof uses finiteness or reduction to a graph.

For a fixed gluing in item 1 the **exact** additional condition is the equivalence in (2) from maps out to cocones by restriction, for every $Z$. Necessity follows from the universal property with the specified cocone. In particular only this part of map descent is needed. One does not need descent for every pair of families, universality of all oriented colimits under base change, or a separate induction on cells. If descent is asserted only for existing colimits one still needs (1).

## 2. The edge test

For $F:A\to B$ this is the following explicit test on the gluing $P_F$ over $I$. Let $i,j$ be the fibre inclusions and $d:i\to jF$ the family of transports in the convention at issue. For each $Z$ take
$$
 u\longmapsto (ui,uj,ud).
 \tag{3}
$$
It must give an equivalence onto the comma of $1_{\mathcal G(A,Z)}$ and $F^*:\mathcal G(B,Z)\to\mathcal G(A,Z)$ with precisely the selected square convention on morphisms. At the level of spaces, over fixed $r:A\to Z,s:B\to Z$ this says that maps with these restrictions classify cells $r\to sF$ with their identifications. Under full matching descent this is automatic. Descent for cocartesian-preserving maps to constant families would instead require the comparison along the transport to be invertible. Already for $A=B=1$ and $Z=I$ the identity of $I$ is missed by that restriction.

If a cylinder $A\odot I$ classifies the intended cells and pushouts exist with the intended mapping property, the representing object of the right side is
$$
 (A\odot I)\amalg_{A\odot\{1\}} B .
$$
This follows by mapping the pushout into $Z$ and taking the fibre at the second endpoint. Thus (3) is equivalent to invertibility of the canonical comparison from this pushout to the gluing, including the match of the transport family. This states exactly which comparison is needed when the edge is handled separately.

As a concrete independent check, in ordinary categories the collage has full ends, empty reverse homs and forward homs $B(Fa,b)$. The arrow $1_{Fa}$ is cocartesian by composition, since restriction induces the identity of $B(Fa,b)$. Any cocone extends by sending $v:Fa\to b$ to $s(v)d_a$. The naturality of $d$ gives compatibility with precomposition in $A$, and functoriality of $s$ gives compatibility in $B$. Every forward arrow factors through $1_{Fa}$, forcing this formula, including the square equation for transformations. That proves (3). The same computation with a directed naturality cell would supply a cell between two composites where an identification of them was used.

## 3. The directed edge obstruction

Use the oriented convention in which the cylinder is $A\otimes I$. Take $F=1_I$. The pushout above is the Gray square $I\otimes I$. See Gepner–Heine, *Colimits in Oriented Category Theory*, <https://arxiv.org/pdf/2608.02592>, Theorems 1.8.1 and 4.3.7 for constant diagrams, with tensor order fixed by the cylinder. Write $d_0,d_1$ for the two transport edges and $u_0,u_1$ for the arrows in the two fibres. The forward hom from $(0,0)$ to $(1,1)$ is
$$
 (u_1 d_0\ \longrightarrow\ d_1 u_0)=[1].
$$
The two paths are distinct with one directed comparison. The hom from $(0,1)$ to $(1,1)$ is terminal. Precomposition with $d_0$ includes just the first endpoint. This is not an equivalence, so $d_0$ fails even the marked 1-lift property. Nor is there a different lift from $(0,0)$ with the same transport. Its target must be $(0,1)$ and that edge is unique. Even without prescribing transport a target $(1,1)$ would have no forward factorization to $(0,1)$. The projection is forced by the specified cocone over $I$. Reversing the directed comparison exchanges endpoints and changes none of these conclusions.

Both fibres in this example are ordinary categories. The product $I\times I\to I$ is the CF-L gluing with identity transport, and its comparison from the Gray square identifies the two paths. Test (3) at $Z=I\otimes I$. The universal Gray cocone cannot factor through that product, because its two composites are inequivalent. This is a failure on mapping spaces, prior to any higher uniqueness question.

This example is in the genuine directed model. It cannot be a counterexample to the full descent theorem in §1. It proves that the directed cylinder and that map descent cannot both apply to this diagram. It also cannot serve as a model of the simultaneous representability assumptions of Question 1. Even in the directed model restricted to $(\infty,2)$-categories one has object gluing and descent for distinguished functors along oriented colimits via classification into the corresponding classifier, but this does not identify the maps in (2). More explicitly, restriction of ordinary straightening to fibres of dimension at most two just restricts the classifying objects. On the walking edge the data $I\xrightarrow{1} I$ classify the product. The oriented colimit still has the hom $[1]$ just computed.

For unrestricted higher fibres another premise must be checked even before forming (2). The hom-wise CF-L axiom permits only fibres of dimension at most two by the higher analysis. Already over one vertex $D^3$ cannot be such a fibre. Descent for diagrams of existing CF-L families does not put an arbitrary object into the domain of that descent statement.

Thus the full matching descent reading gives the claimed Grothendieck formula, including the edge, while the Gray-colimit reading in the intended higher model fails. A statement using only the words “descent for CF-L fibrations” without specifying maps, cells, realizations and cylinder does not select between these assertions. The ordinary lax colimit of a constant diagram uses a cartesian product. It and the oriented colimit agree on the constant point, which explains why testing (1) alone cannot settle the question.
