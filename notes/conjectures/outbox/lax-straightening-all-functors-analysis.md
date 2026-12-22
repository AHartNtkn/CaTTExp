# Lax straightening and descent fail in different degrees

**Answer to Question 1.** Both proposed equivalences fail. No class of maps between the two classes in the question works. The first obstruction already counts 1-cells and survives changing the higher-cell convention. The descent obstruction uses just one unmarked edge. Both examples use ordinary product projections for the fibrations.

**Answer to Question 2.** There is consequently no such natural equivalence. Pullback itself is well defined. There is a positive, separate result on the cocartesian part with the marking in every degree. The companion **Right morphism objects and fibrewise oplax diagrams** proves it for arbitrary parameters. It uses the right morphism object of the **left-enriched** diagram category. Testing only cocartesian 1-arrows is insufficient in unbounded dimension.

## 1. Exactly which categories are compared?

Write $V$ for the category of $(\infty,\omega)$-categories and $U$ for the large $(\infty,\omega)$-category of small ones, using nested universes. Its ordinary higher hom is the **cartesian** functor object
$$
 U(A,B)=\mathrm{Fun}(A,B).
$$
This is the classifier in ordinary straightening. Write $I=D^1$ and $D=D^2=(f\Rightarrow g:0\to1)$, with generating 2-cell $\alpha$. A lax cell of diagrams uses $S\otimes D^k\to U$. A positive-dimensional cell of maps on the total-category side uses $E\otimes D^m\to E'$ over $S$. The latter varies in the **total category**, including fibre arrows. Changing $U$ into the Gray self-enrichment changes the type of a diagram. That enrichment is an oriented category and need not be an ordinary higher category.

By a distinguished cell of a cocartesian fibration we mean a cell with the recursive universal property, cocartesian in odd degree and cartesian in even degree, with the required whiskering stability. Call the class in the question $M_{\ge2}$, and the class preserving all distinguished cells $M_{\ge1}$. For a projection $S\times B\to S$ a positive cell is distinguished iff its $B$-component is an equivalence. This follows from the product hom pullback for 1-cells, iterated in homs. For $1_S$ all cells are distinguished. Pullback preserves the proposed map classes. Indeed a lift in a pullback can be chosen by lifting the base cell upstairs and pairing with the cell downstairs. The hom pullback pasted with the change of base verifies its property. Every distinguished cell is equivalent over its input to such a lift by uniqueness. Repeat in homs. Thus the failure below arises even with legitimate restriction maps on the pieces.

For background on conventions see Gepner–Heine, *Fibrations in Oriented Category Theory*, <https://arxiv.org/pdf/2607.18418>, Remark 2.2.18, §3.2 and Corollary 4.3.15, and *Colimits in Oriented Category Theory*, <https://arxiv.org/pdf/2608.02592>, Theorems 2.2.68–70 and 4.3.2. We work with complete objects and derived fibres throughout.

## 2. Five transformations versus four possible maps

Take
$$
 S=D,\qquad F=\Delta 1,\quad G=\Delta D,\qquad
 X=\textstyle\int F=S,\quad Y=\textstyle\int G=S\times D .
$$

**Diagram side.** A transformation from $\Delta A$ to $\Delta B$ is a map $S\otimes I\to U$ with specified constant ends. Collapsing the two ends separately gives the categorical suspension $\Sigma S$, by Loubaton, *Categorical Theory of (∞, ω)-Categories*, Proposition 2.3.3.6, <https://arxiv.org/pdf/2406.05425>. Thus the **space** of such cells is
$$
 \operatorname{Map}_{V}(S,U(A,B)).
 \tag{1}
$$
Indeed $\Sigma S$ has two vertices, forward hom $S$, terminal endomorphism categories and empty reverse hom. Its maps with endpoints $A,B$ are exactly maps of that forward hom into $U(A,B)$. The direction is unchanged on $S$. This is the suspension using $S\otimes I$, with the interval last. For $A=1$, $B=D$ this is the space of maps $D\to D$. The image of the generator can be any of the following.

| Object images | Image of the generating 2-cell | Number |
|---|---|---:|
| $(0,0)$ or $(1,1)$ | identity on the constant path | 2 |
| $(0,1)$ | $1_f$ or $1_g$ | 2 |
| $(0,1)$ | $\alpha$ | 1 |

The case $(1,0)$ is empty. The walking globe represents the space of cells, and $D$ has no nonidentity equivalences in positive degrees. In particular the five points have distinct components. Even if one tests equivalence inside the directed functor object, an equivalence between transformations would identify them in the core of its hom. That core is exactly the space just computed by the closed adjunction with the two endpoints fixed.

**Fibration side.** A map $X\to Y$ over $S$ is a map $b:S\to D$. In $M_{\ge2}$ it must take $\alpha$ to an equivalence. This leaves exactly **four** choices. An equivalence of such maps cannot add components. All higher choices in the underlying space of maps over $S$ are already accounted for by the globe calculation. Hence for any
$$
 M_{\ge1}\subseteq M\subseteq M_{\ge2}
$$
the hom for this pair has at most four equivalence classes of objects. The mismatch holds before making any choice between lax, oplax or strong modifications. It rules out even an abstract equivalence with the required object assignment. In particular no alternative natural comparison or pullback convention repairs it.

The missing transformation has components $0,1$ and comparisons $f,g$. Its coherence on $\alpha$ is a **directed 3-cell in $U$**, namely $\alpha$ in $U(1,D)$. Preservation of cartesian 2-cells demands an invertible comparison at that spot. This explains why the map excluded in the question's discussion of the walking 2-cell cannot be ruled out in the full-height problem simply by citing a two-dimensional straightening theorem. Formula (1) shows more generally that for constant point source and constant target $B$, the proposed map test imposes invertibility on all images of higher base cells whereas the cylinder imposes none.

## 3. A second obstruction over a point

At $S=1$ both map classes contain **all** functors. Use $A=I$, $B=D$ and the functors selecting $g$ and $f$ in that order. The only possible endpoint components of a transformation between them are identities. In $\mathrm{Fun}(I,D)$ there is no transformation in this direction, since the comparison would have to be an equivalence between $f$ and $g$. In $\mathrm{Fun}^{\mathrm{lax}}(I,D)$ there is one. The required filler is $f\Rightarrow g$. This is precisely the square $I\otimes I\to D$ with the two component edges collapsed. More explicitly, for arrows $r,s$ and components $u,v$ the lax square asks for $su\Rightarrow vr$. For $r=g,s=f$ the unique possible components give exactly $\alpha$. The oplax direction exchanges the ordered pair giving the example.

This discrepancy at dimension two also obstructs taking **all** functors while keeping the specified higher cells. It remains with the marked test restricted to positive mixed cells at distinguished inputs, since over a point the distinguished arrows of $I$ are identities. More fundamentally the ordinary higher category proposed on the fibration side need not exist with these homs and the indicated whiskerings. At the point take the arrow $0\to1$ of $I$ as a transformation between maps $1\to I$, and the lax transformation just exhibited between maps $I\to D$. The two composites obtained by whiskering have values $f$ and $g$. Ordinary higher composition would give an invertible interchange between them by the product square. There is no such cell. Gray-enriched composition is meaningful. The hom counts in §2 and this section apply even if the comparison is only requested on individual hom objects.

## 4. Descent on one unmarked edge

Take $\Gamma=I$ with its edge unmarked and $\gamma$ the constant point. Its oriented colimit is $S=I$, by the tensor formula in Gepner–Heine, *Colimits*, Theorem 1.8.1. Take the two products
$$
 P=I\times I\longrightarrow I,\qquad Q=I\times D\longrightarrow I
$$
projecting to the first factor. Their descent objects are identity transports on $I$ and $D$ respectively.

A map of these descent data in the proposed partially lax limit consists of functors $r,s:I\to D$ and a comparison between them in the directed hom over a point. Choose $r=g,s=f$ for the direction $r\Rightarrow s$, or exchange them for the opposite arrow comparison. Section 3 supplies the required lax transformation. There is no additional composable nonidentity arrow or relation in the index. This object of the descent hom exists even if the comparison must be pseudo on distinguished arrows in the source fibre.

Any map $P\to Q$ over the base, even with **no** preservation requirement, gives a functor
$$
 I\times I\longrightarrow D.
$$
Over the specified pair its two vertical components are forced to be identities. Its square must commute up to equivalence. The inequivalent $f,g$ make that impossible. Replacing the boundary by equivalent data cannot change this. Indeed equivalence of two endpoint functors in the lax hom forces the same object images by evaluation. For the fixed images $0,1$, equivalence forces both directions of comparison in the hom poset $f<g$, hence equality of the selected arrows. This proves failure of essential surjectivity on the **hom** of the two fixed families. Merely restricting the global map class cannot help. As a finite check, allowing all four edges of the square to vary gives 14 directed squares and 10 product squares in $D$. For each assignment of sources and targets, choose the four arrows from $1_0,1_1,f,g$ and test $su\le vr$ or $su=vr$ respectively. The fixed boundary above suffices for the obstruction. The example uses a noninvertible comparison in the limit, as allowed for the unmarked direction. It says nothing against descent when all arrows are marked.

There is a typing issue with the second display of Question 1 in general. On an edge $i\to j$, the transports of two families give $u:P_i\to f^*P_j$ and $v:Q_i\to f^*Q_j$. The endpoint maps $r_i,r_j$ give **two** maps $v r_i,f^*r_j\,u:P_i\to f^*Q_j$. In general there is no transition between the two diagonal homs. One needs the hom in the limit, with this off-diagonal comparison and its coherences. In the example all transports are identities. The diagonal diagram then does exist, and both readings allowing a lax comparison give the same counterexample. A limit that instead requires the edge square of a morphism to commute up to equivalence misses ordinary lax maps already for $P=I$, $Q=I\times I$ and the section with second coordinate $1_I$. For the full proposed class that section is allowed, and its two endpoint values are inequivalent.

This explains the non-implication from a colimit universal property. The total category of a constant family is a product. A free directed comparison is represented by the Gray square. Only a map out of the latter can realize the indicated boundary. Cocontinuity in either variable does not identify these two domains.

## 5. Scope and finite levels

Question 3 is conditional on Question 1 being out of reach. In fact both counterexamples use bases and fibres of dimension at most two. They work at every finite bound $n\ge2$ **when the full cylinders of the question are retained**, including the noninvertible 3-cell in the classifier of 2-categories in §2. Truncating that classifier to an $(\infty,2)$-category changes the comparison on the generating 2-cell. Truncating the total-space mapping convention changes the obstruction of §3 as well.

Abellán–Gagna–Haugseng, *Straightening for lax transformations and adjunctions of (∞,2)-categories*, Theorem A and Theorem 3.5.4, <https://arxiv.org/pdf/2404.03971>, compare $(\infty,2)$-categories. Their theorem uses the $(\infty,2)$-categorical classifier and the corresponding slice enrichment. It does not assert the two full cylinder prescriptions above. For $(\infty,1)$-bases and $(\infty,1)$-fibres, the usual straightening with all over-base maps is the positive result of Haugseng–Hebestreit–Linskens–Nuiten, Theorem E and §5.3, <https://arxiv.org/pdf/2011.08808>. The obstruction in §2 needs a directed 2-cell in the base and in the target fibre. The obstruction in §§3–4 needs one in the target fibre. Neither argument contradicts those results.

The answer concerns the specified universal claims. It does not exclude a different theory that changes the classifier, the allowed coherence at base cells, or which fibrewise transformations occur in descent. In particular the genuine cocartesian counterpart has different source and target enrichments, as detailed in the companion.
