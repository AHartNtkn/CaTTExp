# Right morphism objects and fibrewise oplax diagrams

This answers the independent cocartesian question in Question 2. There is a right-handed version **with the mixed condition at every height**. Requiring pseudo squares just at cocartesian 1-arrows gives a larger object in general (§6). The result is about the mapping objects between ordinary diagrams inside an oriented functor theory. The two unrestricted equivalences in Question 1 fail, as shown in **Lax straightening and descent fail in different degrees**.

## 1. Statement

Write $V$ for the category of small higher categories with the Gray product, $U$ for their ordinary cartesian-enriched classifier and $\mathbb V$ for the Gray **bi**enrichment. Work in the complete $(\infty,\omega)$ model with nested universes. The internal homs are
$$
 [K,Y]_r=\mathrm{Fun}^{\mathrm{oplax}}(K,Y),\qquad
 [K,Y]_\ell=\mathrm{Fun}^{\mathrm{lax}}(K,Y),
$$
right adjoint to $-\otimes K$ and $K\otimes-$ respectively. Write $I=D^1$. Call a positive cell distinguished if it satisfies the lifting universal property in its dimension, with the whiskering tests. For a cocartesian fibration the variance alternates, starting cocartesian. For a cartesian fibration it starts cartesian. A map of fibrations preserves distinguished cells in every degree. In particular a distinguished cell over an equivalence is an equivalence.

For ordinary $F,G:S\to U$ let $X,Y$ be the cocartesian fibrations they classify. Using Gepner–Heine's side convention there is a natural equivalence
$$
 \boxed{\quad
 \mathrm{RMor}_{{}^{\otimes}\!\mathrm{Fun}(S,\mathbb V)}(F,G)
 \simeq \mathrm{Fun}^{\mathrm{lax},\mathrm{cocart}}_S(X,Y).
 \quad}                                                     \tag{1}
$$
The superscript **before** Fun denotes left-enriched (antioriented) functors. The resulting functor category is right-enriched. View $F,G$ there by the comparison to the Gray enrichment on that side. The formula of Colimits Corollary 1.8.4 is $\mathrm{LMor}$ of the **right**-enriched functor category $\mathrm{Fun}^{\otimes}$. There is no automatic operation taking $\mathrm{RMor}$ inside a category given only a left enrichment.

The precise meaning of the right side of (1) is the subcategory of $[X,Y]_\ell$ over $S$ with the following parameter test. A map from $K$ is a functor
$$
               X\otimes K\longrightarrow Y
 \quad\text{over }S
 \tag{2}
$$
whose restrictions at objects of $K$ are maps of fibrations. For every distinguished $n$-cell of $X$, $n>0$, and every $m$-cell of $K$, $m>0$, the image of the mixed $(n+m)$-cell is an equivalence. The cell is tested by $D^{n+m}\to D^n\otimes D^m$ selecting the top generator. All boundary tests are included. No condition is imposed on mixed cells just because the $X$-input lies in a fibre. The projection of each positive mixed cell to $S$ is degenerate. Accordingly one can equivalently require such cells to be distinguished.

We prove the assertion for all small $K$. Two facts do most of the work. First, after taking the **vertical** pullback, the other arrow object still gives a fibration. Second, its classifying diagram is identified by evaluation on free fibrations. This argument does not apply a global duality exchanging the two orders of the Gray tensor.

**Sources for the ingredients.** Below, Fibrations means Gepner–Heine, *Fibrations in Oriented Category Theory*, <https://arxiv.org/pdf/2607.18418>. Colimits means their *Colimits in Oriented Category Theory*, <https://arxiv.org/pdf/2608.02592>. We use Fibrations §§2.2–2.3, 3.2, 4.2–4.3, 4.5 and Colimits §§2.2–2.4, 4.3–4.4. In particular Fibrations Corollary 4.2.7 gives the **other** absolute functor fibration and Proposition 5.1.4 uses it for left morphism objects. The vertical calculation that follows is needed for (1).

## 2. The vertical arrow lemma

For $p:Y\to S$ set
$$
 V_K Y=S\times_{[K,S]_r}[K,Y]_r
$$
along the constant-diagram map, with the projection to $S$ understood. This pullback commutes with change of base. It has fibre $[K,Y_s]_r$. It is defined on arbitrary functors over $S$. Write $O=[I,-]_r$.

**Lemma.** If $p$ is a cocartesian or cartesian fibration, $V_IY$ is one of the same variance. A positive $n$-cell is distinguished precisely when its two endpoint $n$-cells are distinguished and its mixed $(n+1)$-cell is an equivalence.

**Proof in degree one.** Consider vertical arrows $a:x_0\to x_1$ at $s$ and $b:z_0\to z_1$ at $t$. Put $N=S(s,t)$, $M_{ij}=Y(x_i,z_j)$ over $N$. By the hom formula for $O$ (Fibrations Corollary 2.3.24), the whole hom is
$$
 (M_{00}\times_N M_{11})
 \times_{M_{01}\times_N M_{01}} V_I(M_{01}\to N).
 \tag{3}
$$
The two maps to the matching object use $(u,v)\mapsto(va,bu)$ and evaluation at the two ends. In particular the square is $d:va\to bu$ over the identity of a common base arrow. To derive (3), take the hom pullback of $O(Y)\to O(S)\leftarrow S$ at $a,b$. On the base the diagonal assigns the identity square to a base arrow. This imposes exactly the common base and vertical connecting arrow. The last factor on the right of (3) just denotes a pullback at this stage. Its fibration property has not been assumed.

Suppose $p$ is cocartesian. For $f:s\to s'$ choose cocartesian $c_i:x_i\to x'_i$. Factor $c_1a$ through $c_0$ by its hom pullback to get $a':x'_0\to x'_1$ over the identity and $c_1a\simeq a'c_0$. This gives the claimed lift. For any $b$ precomposition with this square pulls (3) back along
$$
                   S(s',t)\xrightarrow{-\,f} S(s,t).
$$
Indeed the three $M'_{ij}\to M_{ij}$ are those base changes by cocartesianness of the $c_i$, and the legs agree using the given invertible filler. For instance, for $M_{01}$ the old and new connecting-arrow factors are related by $V_I(M^\prime_{01})\simeq S(s^\prime,t)\times_N V_I(M_{01})$. This follows because $[I,-]_r$ preserves pullbacks and the constant-diagram maps are natural. This proves the hom pullback for the square. It proves sufficiency for every square with the stated properties. Necessity follows by comparison with this lift. An equivalence of vertical arrows in $O(Y)$ has equivalence sides and invertible filler, as is seen by pasting with an inverse, or by the oriented pullback formula. Conversely these data give an inverse by transport along the sides. Thus comparison with the lift preserves the test. The cartesian proof uses lifts with target fixed and postcomposition in (3). Explicitly, for $f:t^\prime\to t$ and lifts $c_i:z_i^\prime\to z_i$, factor $bc_0$ through $c_1$ to obtain $b^\prime$ with $c_1 b^\prime\simeq bc_0$. The three hom pullbacks now use the map $S(s,t^\prime)\to S(s,t)$ given by postcomposition with $f$. Equivalently use the opposite reversing **all** positive dimensions, including the reversal of $I$. This retains tensor order and exchanges the two lifting variances.

**Proof in higher degrees.** Prove the lemma simultaneously in both variances through dimension $n$ by induction. In (3) the $M_{ij}$ are fibrations of opposite variance through dimension $n-1$. The two whiskerings are maps of these fibrations. By induction the last factor has that variance through $n-1$, with both evaluation maps preserving the specified cells. The pullback therefore has that variance, and distinguished cells in it are detected by the projections. This last fact about limits follows by taking coherent lifts componentwise. For fixed input the spaces of distinguished lifts are contractible and the transition functors carry lifts to lifts. Their limit is contractible, and the required hom pullbacks follow by taking limits of the component pullbacks. The same argument in successive homs handles all degrees. Equivalently use the limit closure of the fibration category in Fibrations §3.3.

Under (3) this detects exactly the two ends and the mixed cell of the original test. Indeed the extra ends in the last factor are the whiskerings of the two end cells, and its connecting cell is the original mixed cell by the iterated oriented hom formula. For the required stability under whiskering in $V_IY$, the two ends stay distinguished. The mixed cell stays an equivalence by the closure calculation of Fibrations Proposition 4.3.6 applied to equivalences, with even duality for $O$. In the formula for pasting a square, whiskering a higher comparison by another square uses only lower-dimensional whiskerings of that comparison. This closure step concerns the mixed cell itself and does not assume that the whiskering square is distinguished. The recursive criterion of Fibrations Proposition 3.2.12 and its dual now apply. Induction proves the lemma. It also proves that $V_I$ sends maps of fibrations to maps of fibrations. $\square$

## 3. Parameters of arbitrary dimension

There are natural identities
$$
 V_*Y\simeq Y,\qquad V_{K\otimes L}Y\simeq V_K(V_LY).
 \tag{4}
$$
They follow by currying and pulling back the two constant diagrams. In the second formula the intermediate requirement over $S$ is precisely constancy in $L$ and then in $K$.

Iterate the lemma for cubes $I^{\otimes j}$. An $n$-cell is distinguished iff its restrictions at vertices are distinguished and its mixed cells at all positive atomic faces are equivalences. Here an atomic face uses a vertex or the generating interval in each factor. To see the induction, apply the arrow lemma with coefficients $V_LY$. Its mixed arrow lies over an identity, so being an equivalence is the same as being distinguished. Applying the induction hypothesis to it gives precisely the faces using the new interval. Applying it to the two ends gives the other faces.

The atomic test implies the test for **every** cell of the cube. One can make the closure argument with $n$ fixed. Precompose the input $D^n\otimes K\to Y$ with the cube collapse $I^{\otimes n}\to D^n$ carrying the top cell to the generator. The collapse is obtained recursively by the suspension quotient $A\otimes I\to\Sigma A$ (Loubaton, Proposition 2.3.3.6, <https://arxiv.org/pdf/2406.05425>). Curry to a map $K\to[I^{\otimes n},Y]_\ell$. The positive cells whose evaluation on the top cube cell is an equivalence are closed under composition and lower whiskering by Fibrations Proposition 4.3.6. The cube is generated by its atomic faces, as in the proof of Theorem 4.2.5 there. This argument uses no hypothesis about distinguished proper faces of the input $n$-cell. In particular all maps of parameter cubes act by maps of fibrations.

Cubes are dense (Fibrations Theorem 2.2.29). Take the limit over the opposite category of cubes mapping to $K$ and use the same limit argument as in §2. This limit in the slice is $V_KY$, since the tensor preserves colimits separately. More explicitly a map from $T\to S$ into it is a map $T\otimes K\to Y$ over the fixed projection to $S$. This argument covers even the empty parameter. The test on all mixed cells follows in both directions by restriction. For a globe in $K$ use its cube collapse, and for a cube in $K$ use its atomic globes. We have proved
$$
 \begin{gathered}
 V_KY\to S\text{ is a fibration of the same variance,}\\
 \text{with the vertex and positive mixed tests of §1.}
 \end{gathered}
 \tag{5}
$$
The construction is contravariant in $K$, functorial in maps of fibrations and commutes with base change. Constant diagrams $Y\to V_KY$ preserve distinguished cells.

Consequently the space of (2) with the test in §1 is
$$
 \operatorname{Map}_{\mathrm{coCart}(S)}(X,V_KY).
 \tag{6}
$$
Here Map is a space, and the morphisms preserve all distinguished cells. This also exhibits the represented subcategory once we identify (6) with the functor of points of the left side of (1).

## 4. Identifying the classifying diagram

Write $[B,Y]^c_S$ for the full subcategory of the **cartesian** functor category over $S$ on maps of cocartesian fibrations, and $O_K A=[K,A]_r$. The ordinary higher functor $O_K:U\to U$ acts on a family $T\times A\to A'$ by using
$$
 T\times O_K A\longrightarrow O_K(T\times A)
                 \longrightarrow O_K A'.
 \tag{7}
$$
The first map inserts constant $T$-diagrams. It uses preservation of products by $O_K$. This is a cartesian-enriched action. Substitution follows by functoriality of the constant diagrams and product projections, including on strings of parameters. Equivalently transpose using $(T\times O_K A)\otimes K\to T\times(O_K A\otimes K)$.

We claim a natural equivalence of **ordinary higher diagrams**
$$
                 \mathrm{St}(V_KY)\simeq O_K\circ\mathrm{St}(Y).
 \tag{8}
$$
Identifying the individual fibres alone would not prove this. Here is the comparison including the action on higher arrows of $S$.

For any cocartesian $B\to S$ there is a natural map
$$
 O_K([B,Y]^c_S)\longrightarrow [B,V_KY]^c_S .
 \tag{9}
$$
Put $A=[B,Y]^c_S$. Transpose the composite over $S$
$$
 O_K A\times B\longrightarrow O_K A\times V_KB
      \simeq V_K(A\times B)\xrightarrow{V_K(\mathrm{ev})} V_KY .
$$
The first map inserts constants in $B$. The evaluation in this formula is ordinary cartesian evaluation. To check the landing condition fix an object $k:K\to A$. The adjoint of its image is
$$
 B\otimes K\to B\times K\xrightarrow{(k,1)} A\times B
                \xrightarrow{\mathrm{ev}}Y.
$$
At each vertex this preserves distinguished cells by definition of $A$. Every positive mixed cell maps to an equivalence since both projections of the top mixed cell are degenerate. Thus (5) applies. The target in (9) is full on these objects.

The comparison is contravariantly natural in $B$ with **cartesian mapping objects**. To check parameters, take a family $a:T\times B'\to B$ of maps of fibrations. Precomposition on the left of (9) is (7) applied to precomposition by $a$. On the right use precomposition by $a$ itself. After uncurrying, both maps on $T\times O_K A\times B'$ are evaluation after inserting the constant $T$ and $B'$ diagrams and applying $O_K$ to $a$ in the argument slot. This is the naturality of the constant-diagram map for $a$. For a string of such families the identical formula inserts the constant of the product of the parameters. All composition and identity coherences follow by functoriality, since splitting that constant into its projections gives the product of the constants. For postcomposition by $Y\to Z$ the same check applies with the extra map after evaluation. Restriction in $K$ commutes with constants and evaluation by the internal hom adjunction.

Now take $B=S_{x/}=x\downarrow S$, the free cocartesian fibration at $x$. Recall the cartesian straightening formula
$$
      \mathrm{St}(Y)(x)=[S_{x/},Y]^c_S\simeq Y_x .
 \tag{10}
$$
In the first description the action is precomposition by the family of maps between representables. Indeed ordinary straightening identifies these free objects with $S(x,-)$, so this is enriched Yoneda. Equivalently use Fibrations Theorem 4.5.6 and Colimits Theorem 4.3.2 with the top row of (4.2) in §4.4. The second equivalence evaluates at $1_x$. By the parameter naturality just proved, (9) gives a transformation of the diagrams in (8). After evaluation at $1_x$ it is precisely $O_K$ of evaluation, with target $(V_KY)_x=O_K(Y_x)$. Hence it is an equivalence at every object. This proves (8).

The comparison also commutes with restriction along $u:S'\to S$. In (10) restriction is given by the natural map $S'_{x/}\to u^*S_{ux/}$ followed by evaluation of the restricted family. Inserting constant parameters and applying evaluation commute with that map and with pullback. This proves the claimed base naturality without choosing a cleavage. Similarly iterating (9) inserts two constant diagrams, which agrees with the single constant diagram in (4).

## 5. The enrichment and the equivalence

The category of antioriented functors from $S$ into $\mathbb V$ has right cotensors formed pointwise. Here is the calculation. The left-enriched action of $G$ on a hom $P=S(x,y)$ is
$$
 P\otimes Gx\longrightarrow Gy .
$$
For the right cotensor, transpose
$$
 P\otimes O_K(Gx)\otimes K\longrightarrow P\otimes Gx\longrightarrow Gy .
$$
The associativity of the ordered tensor and the evaluation equations give the action and its coherences. For the universal property, currying a parameter on the right commutes with the actions on the left. Equivalently curry each term of the enriched naturality diagram, whose arguments are strings of homs acting on the left, and take its limit. This gives the right cotensor. For ordinary $G$ its action factors through $P\times Gx$. The transposed action therefore comes from (7), so the right cotensor again lies among ordinary diagrams. See also Gepner–Heine, *Oriented Category Theory*, §4.1, <https://arxiv.org/pdf/2510.10504>, for the two sides of enriched functor objects.

Now evaluate the left side of (1) on $K$. We obtain the following equivalences of spaces.
$$
\begin{aligned}
 &\operatorname{Map}_V(K,\mathrm{RMor}_{{}^{\otimes}\!\mathrm{Fun}(S,\mathbb V)}(F,G))\\
 &\simeq \operatorname{Map}_{{}^{\otimes}\!\mathrm{Fun}(S,\mathbb V)}(F,O_KG)\\
 &\simeq \operatorname{Map}_{\mathrm{Fun}(S,U)}(F,O_KG)\\
 &\simeq \operatorname{Map}_{\mathrm{coCart}(S)}(X,V_KY).
\end{aligned}
$$
The first equivalence is the right cotensor. The second is full faithfulness on underlying categories, Colimits Theorem 2.2.70 on the left-enriched side. The last uses ordinary straightening and (8). Formula (6) proves (1) by Yoneda. The map to the unrestricted relative lax hom is an inclusion. On each test space it selects components by preservation of distinguished cells, a property invariant under equivalence.

Composition has the required order. For parameters $K,L$, maps $X\to V_KY$ and $Y\to V_LZ$ compose by applying $V_K$ to the second map, then using (4). In cylinder form this is
$$
 X\otimes K\otimes L\longrightarrow Y\otimes L\longrightarrow Z.
$$
The comparison of §4 takes this to the same right-cotensor composition by the iterated constant-diagram formula. The unit is $K=1$ (the point), and the string formula proves associativity coherently. This yields compatibility with all globular boundaries, compositions and base changes. It gives a right-enriched equivalence on the indicated objects. It gives no unrestricted ordinary higher-category straightening with every lax fibre cell.

## 6. Why marking only 1-arrows changes the answer

Take $S=D^2=(f\overset{\alpha}{\Rightarrow}g)$, $X=0\downarrow S$. Its objects are $o=1_0,F=f,G=g$. Besides identities it has radial arrows $r:o\to F$, $s:o\to G$, a vertical $k:F\to G$, the composite $kr$ and one nonidentity 2-cell $b:kr\to s$ over $\alpha$. The nonidentity cocartesian arrows are $r,s$, and $b$ is cartesian by the hom lift with target $s$.

Let $B$ be the one-object strict 2-category with monoidal hom poset $x<e$, multiplication minimum and unit $e$. Take the constant target $Y=S\times\Sigma B$. The two maps $X\to Y$ selecting the two vertices of the suspension preserve all distinguished cells. Vertical lax transformations between them correspond to functors $X\to B$ by the suspension quotient of $X\otimes I$. Send $r,s$ to $e$, and send $k$ either to $e$ or to $x$. In the latter case $kr$ goes to $x$ and $b$ goes to the noninvertible cell $x\to e$. Both choices are pseudo at every cocartesian 1-arrow. They are inequivalent, since their restrictions to the edge $k$ with fixed ends in the suspension have inequivalent mixed cells $x,e$. Equivalently, an invertible modification would identify those cells after conjugation by equivalences, and the only equivalence of the monoidal poset as a 1-cell of $B$ is $e$.

Only the first passes (5). In fact in the right morphism object the space of transformations between these two maps is connected. By (1) it requires $b$ to have invertible mixed comparison, forcing $k=e$ with unique remaining data. One can check the count independently by taking $F=S(0,-)$ in the cotensor calculation of §5 and applying ordinary Yoneda to $O_KG$. This gives $G(0)=\Sigma B$ as the right morphism object, with just one 1-arrow between the selected vertices. Thus the 1-arrow-only condition cannot give this counterpart.

**Dimension bound.** For target fibres of dimension at most two the positive mixed tests in total dimension three and above are automatic. Indeed for fixed endpoints $x,y$ the fibre of the first hom over $f$ is the hom in the target fibre from $f_!x$ to $y$, by a cocartesian lift. It is therefore an $(\infty,1)$-category. The fibre of the second hom over a specified base 2-cell is a mapping space in such a category by a cartesian lift. An arrow over an equivalence in that second hom fibration factors through a lift by a fibre arrow, hence is invertible. The same holds successively in higher homs. The distinction is essential for the unbounded question.
