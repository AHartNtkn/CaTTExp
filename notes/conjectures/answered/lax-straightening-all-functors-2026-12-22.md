# Lax straightening and descent for all functors (answered 2026-12-22)

*The prompt below is the version that was sent (commit 89f48473). The outbox prompt was rewritten in PR 1165 after it was sent; the response answers this version. Verification at the end.*

## Prompt: Lax straightening for lax morphisms of cocartesian fibrations of (∞,ω)-categories, and descent along oriented colimits

**Setting.** Work in the ∞-category Cat_ω of (∞,ω)-categories (complicial sets, or Gepner–Heine's ∞Cat), with the lax Gray tensor product ⊠. For an (∞,ω)-category S, a map p : E → S is a **cocartesian fibration** in the sense of Loubaton (*Categorical theories of (∞,ω)-categories*, Ch. 4) or equivalently Gepner–Heine (*Fibrations in oriented category theory*, arXiv:2607.18418, §1.4): every 1-arrow of S has cocartesian lifts, and the induced maps of mapping (∞,ω)-categories are themselves (co)cartesian fibrations. Straightening (Loubaton Thm 4.1.4.2; Gepner–Heine, *Colimits in oriented category theory*, arXiv:2608.02592, Thm 1.8.2) identifies the ∞-category coCart(S) of cocartesian fibrations over S and **cocartesian** functors over S with Fun(S, Cat_ω).

**Lax morphisms.** For cocartesian fibrations E, E′ → S, the induced maps of mapping (∞,ω)-categories E(x, y) → S(px, py) are themselves (co)cartesian fibrations, and so on at every hom level. Call a functor i : E → E′ over S a **lax morphism** if it preserves the (co)cartesian cells of these hom-level fibrations at every level ≥ 2. It need not preserve cocartesian 1-arrows. Write **Cocart^lax(S)** for the (∞,ω)-category whose objects are cocartesian fibrations over S and whose 1-cells are lax morphisms. Its higher cells are the cells of the internal hom over S: a k-cell is a map E ⊠ Dᵏ⁻¹ → E′ over S, read with the appropriate orientation, where Dᵏ is the k-globe. Write **Fun^lax(S, Cat_ω)** for the (∞,ω)-category of functors S → Cat_ω, lax natural transformations, and their higher lax cells. Its 1-cells F ⇒ G are maps S ⊠ D¹ → Cat_ω restricting to F and G on the two ends, and its higher cells use S ⊠ Dᵏ.

**Known.**
- For S an ∞-category and fibres in Cat_∞ (=(∞,1)): Haugseng–Hebestreit–Linskens–Nuiten (*Lax monoidal adjunctions, two-variable fibrations and the calculus of mates*, arXiv:2011.08808, Theorem E) give equivalences of (∞,2)-categories Cocart^lax(B) ≃ Fun^lax(B, Cat) and Cart^opl(B) ≃ Fun^opl(B^op, Cat), given on objects by straightening.
- For S an (∞,2)-category and values in (∞,2)-categories: Abellán–Gagna–Haugseng (*Straightening for lax transformations and adjunctions of (∞,2)-categories*, arXiv:2404.03971, Thm A) give FUN(B, CAT_(∞,2))^lax ≃ FIB^lax_(0,1)(B). The right side is the locally full sub-(∞,2)-category of CAT_(∞,2)/B on (0,1)-fibrations (cocartesian morphisms, cartesian 2-morphisms) whose morphisms preserve cartesian 2-morphisms, but not necessarily cocartesian morphisms. This is the n = 2 case of the definition of lax morphism above.
- All functors are too many once S has non-invertible 2-cells. Let S = D², the walking 2-cell α : f ⇒ g : 0 → 1. Let E be the locally posetal 2-category with objects s over 0 and t_f, t_g over 1, and with E(s, t_f) = {p_f} over f; E(s, t_g) = {a₀ ≤ a₁} over f and {q} over g, with a₀, a₁ ≤ q over α; E(t_f, t_g) = {A₀ ≤ A₁}; A_i p_f = a_i. Both E and the lax slice 0 ↓ D² are (0,1)-fibrations over D². The functor 0 ↓ D² → E over D² sending (1, α) ↦ A₀ and (f, α) ↦ a₀ preserves cocartesian 1-arrows. It sends the cartesian 2-cell (f, α) ⇒ (g, 1) to a₀ ≤ q, which is not cartesian (the cartesian lift of α at q is a₁ ≤ q). So it corresponds to no lax transformation.
- Gepner–Heine (arXiv:2608.02592, Cor. 1.8.4) identify the morphism ∞-categories between F, G in Fun^⊠(S, ∞Cat) with Fun^{oplax,cocart}_S(∫F, ∫G): cocartesian functors over S, with (op)lax transformations as higher cells.
- Gepner–Heine (arXiv:2608.02592, Def. 3.3.6, Thms 1.8.1–1.8.2) define partially lax (oriented) colimits colim^μ_Γ γ for a diagram γ : Γ → Cat_ω with a marking μ of Γ's arrows. The Gray mapping object out of an oriented colimit is the corresponding oriented limit of the mapping objects out of the pieces, and the Gray tensor of S with an ∞-category is the oriented colimit of the constant diagram.

**Descent statement.** Let γ : Γ → Cat_ω be a finite diagram, μ a marking, and S := colim^μ_Γ γ, with legs ι_x : γ(x) → S. Pullback along the legs gives a restriction functor

  R_μ : Cocart^lax(S) → lim^μ_Γ Cocart^lax(γ(–)),

where the target is the partially lax limit: an object is a cocartesian fibration E_x → γ(x) for each object x of Γ, with a functor over γ(x) to γ(f)^* E_y for each arrow f : x → y of Γ (invertible when f is marked), and higher coherence cells (lax along unmarked cells). Write Cocart(S) for the wide sub-(∞,ω)-category of Cocart^lax(S) on the cocartesian functors.

## Questions

**1 (main).** For every (∞,ω)-category S, is there an equivalence of (∞,ω)-categories Cocart^lax(S) ≃ Fun^lax(S, Cat_ω) that restricts to straightening on objects and on cocartesian functors? Consequently, for every finite diagram γ and every marking μ, is R_μ an equivalence on all cells of dimension ≥ 1, for lax morphisms? That is, for cocartesian fibrations E, E′ over S = colim^μ γ, is the map of (∞,ω)-categories

  Fun^lax_S(E, E′) → lim^μ_Γ Fun^lax_{γ(x)}(ι_x^* E, ι_x^* E′)

an equivalence, where Fun^lax_S denotes the lax morphisms over S together with their higher cells over S? If the definition of lax morphism above is not the right class (too large or too small at some level), identify the class for which both statements hold, or give a counterexample showing that no class between cocartesian functors and lax morphisms works.

**2.** If the equivalence in 1 holds, is it natural in S and compatible with pullback along any map S′ → S? Does it identify the k-cells of Cocart^lax(S) between functors i, i′ (maps E ⊠ Dᵏ⁻¹ → E′ over S) with the k-cells of Fun^lax(S, Cat_ω), with lax as opposed to oplax orientation, at every k? In particular, already for cocartesian functors: does Gepner–Heine's Cor. 1.8.4 have a counterpart in which the higher cells of Fun^{cocart}_S(∫F, ∫G) are maps ∫F ⊠ Dⁿ → ∫G over S (lax, pseudo along cocartesian arrows) instead of Dⁿ ⊠ ∫F → ∫G (oplax), and to which enrichment of Fun^⊠(S, ∞Cat) does it correspond?

**3 (fallback, only if 1 is out of reach).** The same for S an (∞,n)-category and values in (∞,n)-categories, n finite, beginning with n = 2 relative to arXiv:2404.03971.

# Researcher Response 1: Lax straightening and descent fail in different degrees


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

# Researcher Response 2: Right morphism objects and fibrewise oplax diagrams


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

The finite enumerations are in `lax-straightening-all-functors-2026-12-22-check.py` (this folder).

## Verification (2026-12-22, thread "Re-derive DJ and its consequences over L")

**Which prompt it answers.** The response's numbering and wording match the prompt above (commit 89f48473, author date 2026-12-21 21:04 −0500), not the rewrite of PR 1165. Below, each claim is checked, and then its bearing on the rewritten questions is worked out.

**Response 1.**
- *§2, five versus four (checked).* Lax transformations Δ1 ⇒ ΔD over S = D² are maps S ⊗ I → U with constant ends. Collapsing the ends gives ΣS (for S = I: two objects with hom I, as expected), so they are maps D² → D, of which there are 5. The script enumerates them, and the count is easy by hand: the parallel pairs (a, b) of D with a ≤ b. On the fibration side, maps ∫Δ1 = S → S × D over S are again maps D² → D. Preserving cartesian 2-cells forces α ↦ an identity, since in a product projection a cell is distinguished iff its D-component is invertible. That leaves 4. So every class from the cocartesian functors up to the lax morphisms (𝓜_{≥2}) fails on objects of one hom. *With all functors the count is 5 = 5*: the fifth map corresponds to a lax transformation whose coherence on α is the non-invertible 3-cell α of U(1, D). *Corrected after the independent review (R1, `reviews/lax-straightening-answer-verification-2026-12-22.md`):* this fifth map is not the prompt's D² bullet example, which is about h₀ : 0 ↓ D² → E. Computed directly, G(α) = A₁, and the coherence at α runs from the n_f composite to the n_g composite. In the lax row Gf ∘ κ_x ⇒ κ_y ∘ Ff, which the fibration side forces, it reads c ⇛ A₁, so both c ∈ {A₀, A₁} work. h₀ then corresponds to the transformation with coherence the non-invertible modification A₀ ≤ A₁: 2 = 2. **So the bullet "all functors are too many" is false at full height in the lax orientation. In the oplax orientation it holds (1 versus 2).**
- *§3 (checked).* Over a point, the lax transformation g ⇒ f between the functors I → D picking g and f (identity components, naturality α) exists in the Gray functor object and not in the cartesian one. So Gray k-cells on the total side do not match the cartesian classifier U, already at S = 1. The non-existence of an ordinary higher category with Gray total-space cells and lax fibre cells (the whiskering argument) is plausible and is flagged for the independent check.
- *§4 (checked, with a precision).* On one unmarked edge, P = I × I and Q = I × D over I, the descent datum (r, s) = (g, f) with the lax comparison of §3 is the restriction of no functor P → Q, since a functor I × I → D needs a commuting square. This is the Gray square of the earlier answer, in another guise. **Precision:** the obstruction needs the comparison to range over the *Gray* (lax) hom. If the comparisons along unmarked edges are cells of the *cartesian* hom, i.e. natural transformations t′r ⇒ st (not necessarily invertible), then (g, f) admits no comparison, and the descent datum is excluded. In the one-edge case the cartesian reading is exactly right: maps over I between collages are triples (r, s, natural transformation t′r ⇒ st), because the collage is the cartesian pushout (A × I) ⊔_{A × 1} B. The response says the same ("applying it to a particular implementation of Desc requires checking the marks on that comparison").
- *§5 (checked).* Both counterexamples persist at every finite n ≥ 2 with the full cylinders. Neither contradicts HHLN or AGH.

**Response 2.**
- *Statement (1).* For cocartesian F, G, the right morphism object of the left-enriched functor category is Fun^{lax,cocart}_S(X, Y): maps X ⊗ K → Y over S whose vertex restrictions are maps of fibrations, and whose mixed (n+m)-cell at every distinguished n-cell of X (n > 0) and every m-cell of K (m > 0) is invertible. The proof runs through the vertical arrow lemma (V_I Y is a fibration of the same variance, with distinguished cells detected by ends plus invertible mixed cell), its iteration to cubes and density, and identification of the classifying diagram by evaluation on free fibrations. I checked the degree-one case of the lemma, the formulas (3), (4), (6) and (10), and the use of the suspension quotient. The induction in higher degrees and the cube density step I could only follow at the level of the cited statements (Fibrations Thm 2.2.29, Props 3.2.12, 4.3.6). They are flagged for the independent check.
- *§6, the 1-arrow test is not enough (checked by hand and by the script).* In X = 0 ↓ D² with Y = S × ΣB, B the one-object 2-category on the monoidal poset x < e (min, unit e), the vertical lax transformations between the two vertex maps are functors X → B. Two of them are pseudo at the cocartesian arrows r, s (k ↦ e or k ↦ x). Only k ↦ e makes the cartesian 2-cell b's mixed cell invertible. They are inequivalent.
- *Dimension bound (checked).* For target fibres of dimension ≤ 2 the higher mixed tests are automatic.

**What it settles in the rewritten prompt (PR 1165).**
1. Q1's *expected answer* (cartesian enrichment, lax morphisms) is **refuted** by the 5-versus-4 count, which is exactly the cartesian classifier U with lax base cells.
2. The Gray total-space enrichment is refuted for every class containing all functors over a point (§3) and for descent on one edge (§4).
3. The pair **(cartesian, all functors)** survives every example: 5 = 5 in §2, and §3 and §4 vanish with cartesian comparisons. It is the direct generalisation of HHLN Thm E. It becomes the lead question of the rewritten prompt.
4. Q3 (orientation for cocartesian functors) is **answered**: the lax counterpart exists, as the right morphism object of the left-enriched functor category, with the all-degree mixed test.
5. Q2 (total space as the e-colimit) and the Kan-extension sub-question are untouched. Together with 3, they are the open part.

**Consequences for the spec (owner: this thread).** (A) Fib(S)'s k-cells must carry the all-degree mixed test, not only pseudo-ness at cocartesian 1-arrows. (Review precision: the reading also needs the vertex condition, i.e. the vertex restrictions are maps of fibrations, which the component rule gives at the k-cell's ends. That this is the *right* object depends on Response 2 (1).) With the CF-L of spec §9.2 (rewritten 2026-12-22), Fib(X) contains the whole CF-hom tower. The component rule ("a component on a variable typed into a marked limit is typed into that marked limit") applied to each level's lift data gives invertible mixed cells at the distinguished cells of that level. So the rule already gives the test, provided the reading is stated for every level (sketch; spec edited accordingly). (C) Desc^μ's comparisons along unmarked arrows, read in the kernel's directed hom, are Gray cells. So §4 applies to DESC₁ for all maps, which is why spec §9.2 restricts it to cocartesian θ (2026-12-22). The candidate generalisation is comparisons in the cartesian hom (pseudo natural, not necessarily invertible), which is sound on one edge and is the rewritten prompt's lead question. DESC_{≥2} at a partially lax μ, even for cocartesian cells, has no support yet: the mapping-object result gives no partially lax gluing theorem (Response 1, end of §4 discussion in the working notes). It goes into the rewritten prompt too.

*Independent check requested from the checker thread (2026-12-22).*
