# Finite pushouts and what they detect at a crossing

Here is an abstract calculation for the density revision of round six. It uses both variances, without exponentiability of a map into the object being tested. It proves a gluing result for the **right side** of (COLL) and gives a precise obstruction to using it for the two smallest cases.

Use the finite total-space lemma for a pushout of cocartesian fibrations with preserving legs, as in the pushout argument under (D)² in the question. The proof by fibrewise localisation is in *The source variable by fibrewise localisation*, §§2–3, <https://github.com/AHartNtkn/CaTTExp/blob/73fa6729b0fef933b56fdd6818f72a6014ffa8e7/notes/conjectures/outbox/truncation-from-homs-at-points-source-variable.md>. We use the pushout only, with its arbitrary change of base. Use also the points-only detection for preserving comparisons from that argument, §5 with $V=\operatorname{Core}(S)$, using the product cylinder and item 6. In this use every groupoid point factors through $V$ by the core rule.

## 1. Replacing a fibre on a cosieve

Let $D\to I$ have ends $L,R$. Write $\mathcal F(D)$ for the category of cocartesian fibrations with preserving maps. Suppose $P\in\mathcal F(D)$ and $b:P|_R\to K$ is preserving over $R$. Extend $P|_R$ and $K$ to $D$ by postcomposing their projections with $R\to D$. Write $j_!$ for this operation. This is extension by empty fibres off $R$. Indeed $R\to D$ is a pullback of $\{1\}\to I$. Lifts starting in $R$ stay there, including on the entire pseudo comma, since an arrow out of 1 is constant. The relative hom checks are unchanged by fullness. Thus both extensions are fibrations, and restriction followed by inclusion gives a preserving map $j_!(P|_R)\to P$. Form
$$
                P[b]=P\amalg_{j_!(P|_R)} j_!K
$$
in $\mathcal F(D)$. Its underlying pushout and all its restrictions are computed on totals. At $L$ it is $P|_L$, at $R$ it is $K$. All these identifications come from the pushout legs.

Fix $x:G\to L$ with $G$ groupoidal, or more generally $x:U\to L$ with arbitrary domain. Set $P=x\downarrow D$. Its restriction to $L$ is $x\downarrow L$ by fullness. There is a natural equivalence
$$
 \operatorname{Map}_{\mathcal F(R)}((x\downarrow D)|_R,K)
 \simeq
 \{E\in\mathcal F(D),\ E|_L\simeq x\downarrow L,\ E|_R\simeq K\}^{\simeq}.
                                                                    \tag{A}
$$
On the right the two identifications are data and the space includes only equivalences of such data. From left to right use $P[b]$. Conversely the identity section over $x$ in the left fibre of $E$ extends by freeness to $P\to E$. Its restriction over $R$ is the required $b$. On $L$ the extension is the specified identification by the same free property. Thus $P[b]\to E$ is preserving and an equivalence on the two ends, hence an equivalence by detection. A groupoid point into $I$ splits by its two values, as in the question's proof of (D)². In the other composite the map from $P$ is the pushout leg, again by freeness. These constructions are natural on spaces, including the paths at both ends.

## 2. A fixed-endpoint colimit formula

Take a pseudo pushout of objects over $I$, all with the same specified ends and with the legs the identity there. The pushout $D$ has these same ends by item 7 and its dual at the two inclusions into $I$. In (A), restriction along a leg acts by the evident map of commas. This follows by restricting the preserving extension and testing it on the identity section. Descent for the pushout computes the right side of (A) as a pullback of the corresponding spaces for its three terms. The endpoint specifications are constant on the span, whose nerve is contractible. Consequently
$$
       (x\downarrow D)|_R \simeq
             \operatorname{colim}_{i} (x\downarrow D_i)|_R            \tag{B}
$$
in $\mathcal F(R)$ by Yoneda, and on totals by the finite total-space lemma. It holds also with the other variance after exchanging ends.

For $x=1_L$ the left side is $H_D$. Thus it is the pushout of the $H_{D_i}$ both as cocartesian fibrations over $R$ and as cartesian fibrations over $L$. In particular for fixed $f_0,f_1$ the **space of maps preserving both** out of $H_D$ into the prescribed crossing object is the pullback of the three corresponding spaces. To see this, mapping over both coordinates is mapping from a pushout of totals in the slice. For preservation over $R$ take the fibre of the preserving mapping comparison over the map to the product fibration $L\times R\to R$, and dually over $L$. Intersect these two subspaces, each a union of components. Equivalently a map on the total is preserving in each variable just when all its restrictions are. No assertion that arbitrary maps of lax families glue is used.

Hence for any fixed target the objects with the mapping property (COLL) are closed under these fixed-endpoint pushouts. The left mapping space satisfies the identical pullback formula by the ordinary universal property. One may fix the endpoint maps throughout and then take the total over their space. The same argument works for a contractible finite tree of such pushouts. A noncontractible graph requires keeping track of its endpoint colimits.

## 3. Why this leaves a precise issue even at two points

Specialise to $L=R=\top$. Here (A) reads
$$
 \operatorname{Map}(H_D,K)\simeq
 \{ E\to D\text{ cocartesian},\ E_0\simeq\top,\ E_1\simeq K\}^{\simeq}.
$$
Thus **all** these extension tests, not only the test with $K=H_D$, agree for $\Sigma H_D$ and $D$ by restriction along the evaluation $e:\Sigma H_D\to D$. Indeed the induced map on the crossing hom is the identity by the suspension hom formula. In particular testing all extensions of this kind cannot separate a putative counterexample to (SUSP) from the suspension. This applies equally to the walking retraction and the walking arrow.

More explicitly, write $Q=H_D$. For any $A$ over $I$ and any choices of the two images of the poles, the comparison of (COLL) for $D$ is exactly
$$
 \operatorname{Map}_{/I}(D,A)_{\rm poles}
 \xrightarrow{e^*}
 \operatorname{Map}_{/I}(\Sigma Q,A)_{\rm poles}
 \simeq \operatorname{Map}(Q,A(a_0,a_1)).
$$
The right equivalence is the suspension universal property. Thus $e$ is an equivalence if this comparison holds for every $A$. It suffices that the identity of $Q$ be in the image for $A=\Sigma Q$ and that $e^*$ be injective on components at $A=D$ with these poles. The former supplies a retraction and the latter the other composite. In contrast, (A) already represents that same identity by the free fibration in **every** structure. Identifying the free fibration or its extension property does not supply the retraction.

The unresolved step is to pass from the extension data to a map on $D$. Applying (B) to a pushout presentation of the *hom* alone cannot do that. It needs a pushout presentation of the object over the interval, or another way to construct the map on that object.


## 4. Change the crossing by a pushout

For any $u:Q\to Q'$ form
$$
                     D[u]=D\amalg_{\Sigma Q}\Sigma Q' .
$$
Then $H_{D[u]}\simeq Q'$ by (B), since the span on crossings is $Q\leftarrow Q\to Q'$ with the first map the identity. The suspension comparison for $D[u]$ is the new pushout leg. The following consequences take place in the abstract structure.

* If $Q'$ is groupoidal the leg is an equivalence by the groupoidal crossing case in the question. Thus every putative extra datum on $D$ is lost under **every** such change of the crossing, even if the map into the groupoid is far from surjective. In particular $D\amalg_{\Sigma Q} I\simeq I$.
* If $u$ has a retraction $r$, then $e$ is a retract of the new leg as a map. Use $1_D$ and $e\circ\Sigma r$ on the pushout. Thus proving the two-point case at a single crossing $Q'$ proves it simultaneously for all its retracts. A failure at $I$ propagates to every non-discrete finite poset taken as an ordinary crossing shape. For a comparable pair $p<q$ send the upper set of $q$ to 1 and its complement to 0. The inclusion of that pair is a section. This last argument uses the indicated poset maps, so applies to a chosen presentation equipped with these maps.
* More generally, if $Q'$ is any crossing for which the two-point case is known, restriction along $e$ is an equivalence on maps into an object $A$ with given poles **after pulling back** along
$$
        \operatorname{Map}(Q', A(a_0,a_1))\longrightarrow
        \operatorname{Map}(Q, A(a_0,a_1)).
$$
Indeed the resulting projection is exactly restriction from $D[u]$ to $\Sigma Q'$, by the pushout. This includes all comparisons that factor through a groupoid, with the factorisation given. In particular, for $Q=I$ it gives existence and uniqueness whenever the specified 2-cell is invertible, by taking $Q'=\top$. It leaves the non-invertible generator itself untreated.
