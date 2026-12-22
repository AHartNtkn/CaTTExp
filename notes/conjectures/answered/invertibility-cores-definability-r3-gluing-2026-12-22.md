# Detecting monic fibrations by collapsing the internal globe family

Here is a consequence of item 7 for arbitrary interpretations. It does not assume any underlying forgetful functor. Throughout, item 7 applies to the indicated fibrations, is stable under change of base and includes the pseudo base-change clause. For applications using the comma criterion one needs it for the maps that satisfy that criterion. Strengthening the fibration definition independently can change the conclusion of those applications.

## 1. An absolute detection lemma

**Lemma.** Suppose $p:M\to W$ is both monic and a cocartesian fibration. If the **internal** globe evaluation of $W$ factors through $p$, then $p$ is an equivalence.

Write $K$ for the groupoidal index of all globes and $V=K\times_N U$ for the evaluation domain. Form just one pseudo pushout
$$
 Z=W\amalg_{V}K
$$
using evaluation and the projection. The projection need not itself be a fibration. Denote its legs by $q$ and $l$.

**First, $Z$ is groupoidal.** Compare the pushout tensored with $I$ with the pushout multiplied by $I$. Both operations preserve the pushout. The map $W\otimes I\to Z\otimes I$ inverts every mixed generator since $q$ takes every globe to a constant one up to the pushout comparison. The same is true on $V$ by the comparison with the leg from $K$, and $K\otimes I\to K\times I$ is an equivalence. By mixed localisation these maps give a compatible cocone from the product diagram to $Z\otimes I$. Compatibility, including the path on the overlap, lifts because restriction along each localisation is the inclusion of components on mapping spaces. Thus $Z\otimes I\to Z\times I$ has an inverse. Check one composite on the tensor legs and the other on the product legs after precomposing by the localisations. Equivalently the restriction on spaces of cocones is monic for any target, and for target $Z\otimes I$ its image contains the identity cocone. By the known groupoid-core formula the identity of $Z$ lifts through its groupoid core. This proves the assertion. No claim was made that $V\to W$ is dense.

**Next, glue.** Over $W$ take $p$, over $K$ take the identity. On $V$ they agree because a split mono is an equivalence. Pseudo gluing gives $p':M'\to Z$ restricting to these fibrations. It is monic. To see this, base change the pushout first along $p'$ and then along the pullback of $p'$ to $M'$. Both base changes preserve these colimits by item 7. The map $M'\times_Z M'\to M'$ is thus the colimit of the analogous projections on the three pieces, each an equivalence. This argument uses only stability under pullback, not descent of an extra property of fibrations. In particular $M'$ is groupoidal, since a mono reflects invertibility of cells by collapse and the groupoid core has the lifting rule.

**Finally, $p'$ has a section.** For detail on this step, inside the groupoid $Z$ form the full restriction $F$ to points where the fibre of $p'$ is inhabited. The fibre is a proposition by monicity. For the generic point $z$ put $D_z=*\times_Z M'$ and test invertibility of $D_z\to *$. The inverse supplies the lift and a lift implies invertibility by monicity. This is the invertibility-of-a-map predicate of item 4, equivalently the $(-2)$-truncation test on the fibre. The restriction $F$ is groupoidal, again by monicity. The test at the generic point of $F$ therefore supplies a section of the pullback of $p'$ to $F$. In this reasoning generic points can have groupoidal parameters, as in the question. There is no inference from the existence of global elements in unrelated fibres to a choice of a family of elements.

Both legs into $Z$ land in $F$. For $l$ this follows from the identity restriction. For $q$ it follows by the point test on $W$, since the original evaluation includes the $0$-globes with their parameter. The two factors are compatible by monicity of $F\to Z$. The pushout now gives $F\simeq Z$. Thus $p'$ is split monic and an equivalence. Pull back along $q$ to conclude. This proves the lemma.

In particular one only needs to show that a proposed pullback mono is a fibration, given the evaluation lift. Neither an epimorphism hypothesis nor a decomposition of $W$ as the colimit of its globes is required.

## 2. Applying the lemma to low cuts

Fix $d=p-1$. For a mono $i:C\to Y$ let
$$
 B_i=[\partial D^d,C]\times_{[\partial D^d,Y]}[D^d,Y].
$$
Write $B_i^0$ for its full restriction requiring that the principal $d$-cell and its positive faces in $Y$ be invertible. Say the boundary lifting condition holds if the tautological map $B_i^0\to B_i$ lifts through $[D^d,C]\to B_i$. This is a **single map** with arbitrary parameters by substitution. The point restriction can equally be imposed first on the fixed object $[D^d,Y]$ and then pulled back. The comparison $[D^d,C]\to B_i$ is monic, since its composite to $[D^d,Y]$ is monic.

Suppose $i$ receives ordinary admissible evaluation for the low cut and satisfies this boundary lifting condition. Under the bare relative comma criterion, **every passing map factors through $i$**. The following proof uses the indexed-edge interpretation of item 6 detailed below. It does not assume soundness of $i$. That is the separate direction needed to conclude the lifting rule.

Take a passing $h:W\to Y$ and write $P=W\times_Y C$. The evaluation of $W$ lifts to $P$ by postcomposition. It remains to verify the criterion for $P\to W$.

For the hom calculation, fix $j$-boundaries in $P$ over an arbitrary parameter object $T$, meaning a map $T\to[\partial D^j,P]$. In the slice over $T$ use the induced map
$$
 P_j=T\times_{[\partial D^j,P]}[D^j,P]
 \longrightarrow
 W_j=T\times_{[\partial D^j,W]}[D^j,W] .
$$
For $j=0$ use the original map. For $j>0$ these are the iterated fibred hom maps. Indeed prescribing the next two parallel cells and taking the relative hom amounts to choosing a parameter interval with its ends given, constant in the boundary. The quotient $(I\otimes D^j)\amalg_{I\otimes\partial D^j}\partial D^j=D^{j+1}$ in the companion calculation of (A2) gives exactly the next formula. This calculation is on maps with arbitrary parameters in the slice, since tensor preserves pushouts. All these comparisons are mono by preservation of limits by residuals and pullback. They are pullbacks of the corresponding comparisons $C_j\to Y_j$ with the prescribed image boundary.

At $j=d$ the comparison is an equivalence. In fact $W_d$ maps to $B_i^0$ by the prescribed boundary and $h$. The point tests hold because $h$ passes and the restriction is full. The assumed lift gives a section, including the comparison on the prescribed boundary. Monicity gives the inverse. All further hom tests follow from equivalence.

At $0\le j<d$ consider the relative pseudo comma comparison of $P_j\to W_j$ in the variance in force. A square to be lifted consists of a pseudo family of arrows in $W_j$ over its parameter in $T$ and a lift at the input end. Its image in $Y_j$ has pointwise invertible arrows. At a point such an arrow is exactly a $(j+1)$-cell with the fixed boundary, and $j+1\le d$. To see the inverse with the boundary fixed apply the calculation of §2 of *The two auxiliary invertibility assertions* with a constant boundary, or just collapse the principal cell over that boundary. For $j=0$ this is the hypothesis on arrows.

Here we use the following reading of object-indexed localisation for pseudo families. A family $X\times I\to Z$ inverting its indexed arrows extends along $X\times I\to X\times I^{\rm inv}$. In the relative case take the comparison over the base by uniqueness, since the base family is constant in the interval. Thus the image arrow family is equivalent over the input to a constant one. The constant family lifts from the given input to $C_j$ and hence the original family lifts to the pullback $P_j$. The space of lifts with given input is contractible by monicity. This is an equivalence of the comma comparison, so supplies either variance of adjunction, with every arrow universal. Whiskering stability follows immediately. This use of item 6 is the reading where object-indexed localisation at $x\mapsto(x,e)$ uses the product pushout and tests the indexed edges. If only a pushout for a family **already uniformly invertible** is available, one needs the implication from pointwise to uniform for pseudo families in this paragraph. Section 3 of the companion note suffices for (A1) with groupoidal source, but here the input end need not be groupoid-valued.

This proves the criterion, and §1 gives $P\simeq W$. The assertion about factorisation follows.

## 3. A candidate with the required two introduction operations

The preceding condition need not be an axiom about a particular image formula. If finite lax limits and cell constructors are used as in item 5, form the following strictly positive signature in $C$ over $Y$.

* Include ordinary low-admissible evaluation.
* Include the fibrewise contraction of the kernel pair over $Y$.
* For each diagram in $B_i^0$ include a $d$-cell in $C$ over the indicated $d$-cell in $Y$ with the displayed boundary in $C$.

For the last field the arity is the pullback of the fixed full restriction of $[D^d,Y]$ against $[\partial D^d,C]$ over $[\partial D^d,Y]$. The latter variable expression is a finite lax limit, using only the finite boundary. The field is equivalently a lift from that arity to $[D^d,C]$ with prescribed boundary and projection. There is no full restriction applied to a variable sort, nor any quantification over all parameter objects in the signature. Its initial model is monic by the contraction and has the two lifts by the constructors. The object-indexed and bare comma conventions of §2 therefore give the introduction direction for this finite term.

The remaining soundness issue is precise. One would have to prove that the initial carrier itself has only admissible low cells in $Y$. If a semantic low core exists in a structure, receives ordinary admissible evaluation and satisfies the indicated boundary lifting condition, it is a model of the signature, so initiality gives this soundness in that structure. This observation cannot be used to assume such a core in a proof for arbitrary structures. Nor does knowing that each individual operation preserves admissibility by itself give a subobject of admissible cells in which to run induction. The argument does not establish Question 1.
