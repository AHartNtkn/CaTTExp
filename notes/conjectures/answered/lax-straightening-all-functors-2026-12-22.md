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

---

# Round 2 (rewritten prompt of PR 1165/1177, answered 2026-12-22, commit 4f32b8fa)

## Prompt: Straightening and partially lax descent for all functors between cocartesian fibrations of (∞,ω)-categories, with cartesian cells

**Setting.** Work in the ∞-category V of (∞,ω)-categories (complete Segal Θ-spaces, complicial sets, or Gepner–Heine's ∞Cat). Write ⊠ for the lax Gray tensor product and × for the cartesian product. Dᵏ is the k-globe, and I = D¹. Let U be the large (∞,ω)-category of small (∞,ω)-categories with its **cartesian** self-enrichment, U(A, B) = Fun(A, B), so that k-cells of Fun(A, B) are maps A × Dᵏ → B. For an (∞,ω)-category S, a map p : E → S is a **cocartesian fibration** in the sense of Gepner–Heine (*Fibrations in oriented category theory*, arXiv:2607.18418, §3.2): 1-arrows have cocartesian lifts, and the hom maps are fibrations of alternating variance (cartesian, cocartesian, …) recursively, stable under whiskering. A cell is *distinguished* if it is one of these lifts at its level. Straightening (Loubaton, *Categorical theories of (∞,ω)-categories*, Thm 4.1.4.2; Gepner–Heine, *Colimits in oriented category theory*, arXiv:2608.02592, Thm 1.8.2) identifies cocartesian fibrations over S and cocartesian functors with Fun(S, U). Write ∫F → S for the fibration classifying F.

**The two sides.**
- *Fibration side.* For cocartesian fibrations E, E′ over S, let **Fun_S(E, E′)** be the (∞,ω)-category of *all* functors E → E′ over S, with k-cells the maps E × Dᵏ → E′ over S (cartesian cylinders, constant over S). This is a hom of the slice V/S with its cartesian enrichment, so these homs compose.
- *Diagram side.* For F, G : S → U, a **lax transformation** F ⇒ G is a map S ⊠ I → U restricting to F and G on the ends. Its naturality cell at f : x → y runs G f ∘ κ_x ⇒ κ_y ∘ F f (the lax direction, which is the one the fibration side produces: a functor ∫F → ∫G over S sends a cocartesian lift of f to an arrow that factors through the cocartesian lift in ∫G). Let **Fun^lax(S, U)** be the (∞,ω)-category of functors S → U, lax transformations, and their higher cells (maps S ⊠ Dᵏ → U with the appropriate boundary). Its cells in the U-direction are cells of the cartesian homs of U. Its cells in the S-direction are lax.
- *Partially lax colimits.* For a finite diagram γ : Γ → V and a marking μ of Γ's arrows, Gepner–Heine (arXiv:2608.02592, Def. 3.3.6, Thms 1.8.1–1.8.2) construct the partially lax (oriented) colimit S = colim^μ_Γ γ, with legs ι_x : γ(x) → S, by Gray tensors.
- *Cartesian descent object.* For cocartesian E, E′ over S = colim^μ_Γ γ, let **Desc^×_μ(E, E′)** be the partially lax limit over Γ of the (∞,ω)-categories Fun_{γ(x)}(ι_x^*E, ι_x^*E′). Along an arrow f : x → y of Γ with transports u : E_x → f^*E_y and v : E′_x → f^*E′_y, the coherence datum of a pair (r_x, r_y) is a cell of the *cartesian* hom Fun_{γ(x)}(E_x, f^*E′_y) between v ∘ r_x and f^*r_y ∘ u. It is required to be invertible when f is marked and is arbitrary otherwise. Higher coherences are formed the same way, and all coherence cells are cells of cartesian homs.

**Known.**
- *(∞,1) case.* For S an ∞-category and fibres in Cat_∞, Haugseng–Hebestreit–Linskens–Nuiten (*Lax monoidal adjunctions, two-variable fibrations and the calculus of mates*, arXiv:2011.08808, Thm E) give an equivalence of (∞,2)-categories Cocart^lax(S) ≃ Fun^lax(S, Cat_∞) with all functors over S on the left.
- *Constant families over D².* Let S = D², the walking 2-cell α : f ⇒ g : 0 → 1, F = Δ1, G = ΔD². Lax transformations F ⇒ G are maps ΣS → U with endpoints 1 and D², i.e. maps D² → D². There are 5 of them. Functors ∫F = S → S × D² over S are also maps D² → D², so there are 5 again. Exactly 4 of these preserve the cartesian 2-cells of the hom fibrations, since α must go to an identity. The fifth lax transformation has, as its coherence on α, a non-invertible 3-cell of U(1, D²). So no class contained in the functors that preserve the distinguished cells of degree ≥ 2 matches the diagram side. (With the (∞,2)-truncated classifier the fifth transformation does not exist, which is why Abellán–Gagna–Haugseng, arXiv:2404.03971, Thm A, restrict to maps that preserve cartesian 2-morphisms.)
- *Orientation calibration.* Let E be the locally posetal 2-category over D² with objects s over 0 and t_f, t_g over 1, and homs E(s, t_f) = {p_f} over f; E(s, t_g) = {a₀ ≤ a₁} over f and {q} over g, with a₀, a₁ ≤ q over α; E(t_f, t_g) = {A₀ ≤ A₁}; and A_i p_f = a_i. Both E and the lax slice 0 ↓ D² are cocartesian fibrations over D². The functor h₀ : 0 ↓ D² → E over D² sends (1, α) ↦ A₀ and (f, α) ↦ a₀. It preserves cocartesian 1-arrows, and it does not preserve the cartesian 2-cell (f, α) ⇒ (g, 1). For the classified diagrams, G(α) = A₁, and the coherence of a transformation at α runs from the composite through n_f to the composite through n_g. In the lax direction it reads c ⇛ A₁ with c ∈ {A₀, A₁}, and both choices exist. h₀ corresponds to c = A₀, whose coherence is the non-invertible A₀ ≤ A₁, so the count is 2 = 2. In the oplax direction only one transformation exists, against two functors.
- *Gray cells on the fibration side fail.* Over S = 1, the functors I → D² picking g and f have a lax transformation g ⇒ f (identity components, naturality α) in the Gray functor object, and none in Fun(I, D²). Over S = I with the arrow unmarked and γ the point, take E = I × I and E′ = I × D² over I. The datum (r, s) = (g, f) with that lax comparison is the restriction of no functor E → E′ over I. So both statements below fail if cells on the fibration side, or comparisons in the descent object, are taken in the Gray hom.
- *One edge, cartesian comparisons.* For S = I, a cocartesian fibration is the collage (A × I) ⊔_{A × {1}} B of a functor t : A → B. Functors between collages over I are exactly triples (r, s, natural transformation t′r ⇒ st), so the descent statement below holds for Γ = (• → •) with the arrow unmarked.
- *Cocartesian functors.* Gepner–Heine (arXiv:2608.02592, Cor. 1.8.4) identify the left morphism objects of the right-enriched functor category Fun^⊠(S, V) with the oplax cells Dⁿ ⊠ ∫F → ∫G between cocartesian functors. For the lax order, define **Fun^{lax,cocart}_S(∫F, ∫G)** to have as K-points the maps ∫F ⊠ K → ∫G over S such that (i) the vertex restrictions are cocartesian functors and (ii) the mixed (n+m)-cell at every distinguished n-cell of ∫F (n > 0) and every m-cell of K (m > 0) is invertible. Expected, with a proof idea: it is the right morphism object of the left-enriched (antioriented) functor category, because the vertical arrow object S ×_{[K,S]} [K, ∫G] is again a cocartesian fibration whose distinguished cells are detected by (i) and (ii), and it classifies the pointwise cotensor of G. Testing (ii) only at cocartesian 1-arrows gives a strictly larger object once the fibres have dimension ≥ 3: in 0 ↓ D² into the constant fibration with fibre the suspension of the one-object 2-category on the monoidal poset x < e (min, unit e), two inequivalent transformations pass the 1-arrow test and one passes the full test.

## Questions

**1 (main).** For every (∞,ω)-category S, and cocartesian fibrations E = ∫F, E′ = ∫G over S:
- (a) Is there an equivalence of (∞,ω)-categories Fun_S(∫F, ∫G) ≃ Fun^lax(S, U)(F, G), natural in F, G and compatible with composition, which restricts on objects and cocartesian functors to straightening? Is it natural in S under pullback along any S′ → S? If the diagram side's higher cells must be defined differently for this to hold, which definition works?
- (b) For every finite diagram γ, every marking μ and S = colim^μ_Γ γ, is restriction along the legs an equivalence Fun_S(E, E′) → Desc^×_μ(E, E′)?

Either prove both, or give a counterexample to either, with the smallest S, γ and fibre dimension for which it fails.

**2.** Is the total space of every cocartesian fibration over S = colim^μ_Γ γ the partially lax colimit, in V/S, of its restrictions ι_x^*E, computed with *cartesian* cylinders (E_x × I in place of E_x ⊠ I along unmarked arrows)? This would give 1(b) for maps. In the same vein: for f : A → B and F : A → U, is the left adjoint of restriction f^* : Fun(B, U) → Fun(A, U) computed pointwise by the comma total space localised at the cocartesian cells over A, i.e. by the colimit weighted by Hom_B(f–, b) formed with ×? For B = D², A the point 0 and F = X, the value at 1 is then D¹ × X, rather than D¹ ⊠ X.

**3.** Is Fun^{lax,cocart}_S(∫F, ∫G), as defined above, the right morphism object of the left-enriched functor category, at every height? And does partially lax descent hold for it? That is, for S = colim^μ_Γ γ, is Fun^{lax,cocart}_S(E, E′) the partially lax limit over Γ of the objects Fun^{lax,cocart}_{γ(x)}(ι_x^*E, ι_x^*E′), with coherence cells invertible along every arrow? Or does the mixed test at distinguished cells of degree ≥ 2 obstruct this at a partially lax marking?

**4 (fallback, only if 1 is out of reach).** Questions 1 and 3 for S an (∞,n)-category with values in (∞,n)-categories, n finite, beginning with n = 2 relative to arXiv:2404.03971 and arXiv:2011.08808.

# Round 2, Researcher Response 1: All maps over the base and two different lax constructions


Write $L(A,Z)$ for the right adjoint in $Z$ to $A\boxtimes-$, and
$O(K,Z)$ for the right adjoint to $-\boxtimes K$. Write $[A,Z]$ for the
cartesian functor category. We work with derived mapping spaces, pullbacks
and colimits throughout, enlarging universes for $U$.

| Question | Result |
|---|---|
| 1(a), objects of the hom | Yes, including composition and arbitrary change of base. |
| 1(a), the full hom | No for $L(S,U)$. Yes for Loubaton's enhanced Gray product. |
| 1(b) | No. Even the proposed comparison on objects of the hom can fail to exist. |
| 2, gluing total spaces over an oriented colimit | No, even for the identity fibration. |
| 2, pointwise left Kan extension | Yes with the product marking on the comma construction. |
| 3 | Strong comparison of the **cones** gives descent at all heights. A limit using only cocartesian homs for the comparisons need not even be defined. See the companion on right morphisms. |

The first counterexample needs a directed edge in the base. The second needs
a directed cell mixing a piece with the index. These are different tests.
Question 4 is conditional. Both failures occur with bases and fibres of
dimension at most two and the classifier specified in the question.

## 1. Which straightening theorem applies?

Use [Loubaton, *Categorical Theory of (∞, ω)-Categories*, v2](https://arxiv.org/pdf/2406.05425v2),
denoted by L. Write $\flat$ for minimal marking and $\sharp$ for full
marking. The product $\ominus$ of L, Construction 2.3.1.17 and §3.1.2,
is the **enhanced** Gray product. Put
$$
 H(S,Z)=\operatorname{Hom}_{\ominus}(S^\flat,Z),\qquad
 \operatorname{Map}(T,H(S,Z))=
 \operatorname{Map}_{\rm marked}(S^\flat\ominus T^\sharp,Z^\sharp).
$$
For a globe parameter this uses the underlying $S\ominus D^j$ by L,
Proposition 3.1.3.5. For an ordinary simplex $[n]$ it uses exactly
$S\boxtimes[n]$. In particular the comparison on a base arrow $a:s\to t$
is $G(a)r_s\to r_t F(a)$. This fixes the order of every cylinder below.

Here is the translation of L, Theorem 4.1.4.2, to the question.

* Over $S^\sharp$, mark the distinguished cells of a cocartesian fibration.
  The left cancellation square of L, Definition 3.2.2.15, is the hom
  pullback for a cocartesian edge. The opposite cancellation square is the
  cartesian one. Theorem 3.2.2.24(5) and (5)' alternate these tests in
  successive homs. Lifts with the indicated end fixed are unique up to
  contractible choice by the hom pullback. The squares are squares of
  marked homs as well, since whiskering preserves the distinguished
  classes and the induced equivalence over the base identifies lifts.
  Conversely the marked lifts with the cancellation property exhaust the
  universal ones by uniqueness. Equivalently one can identify the underlying
  classified objects directly. By L, Corollaries 4.1.2.18 and 4.1.2.23–24,
  the universal family is the slice under the point in $U$, since
  $U(1,-)\simeq\mathrm{id}$. Its underlying slice uses $-\boxtimes I$
  (L, §§3.1.2, 3.2.2). This is precisely the universal cocartesian
  fibration of [Gepner–Heine, *Colimits in Oriented Category Theory*](https://arxiv.org/pdf/2608.02592),
  hereafter C, Theorem 1.8.2 and Corollary 1.8.3. Pulling it back identifies both
  assignments on objects over every base.
* Use **classified** left cartesian fibrations over $S^\flat$, obtained
  by pulling back from $S^\sharp$. Over the minimally marked base the
  total marking is minimal by L, Proposition 3.2.2.5. In particular all
  over-base functors are allowed. The adjective “classified” matters
  because every map with minimal markings is left cartesian over this
  marked base.
* By L, Definition 3.2.6.6 and Remark 3.2.6.7 the test of a hom on $T$
  is a map from $E\times T^\flat$ to $E'$ over the marked base.
  Indeed a map of the two products over $S^\flat\times T^\flat$ has
  its second coordinate prescribed. This gives exactly the cartesian
  slice hom of the question. It suffices to check globular sums $T$ by
  density.

Consequently the theorem gives
$$
 H(S,U)(F,G)\simeq [E,E']_S.                                      \tag{1}
$$
This is an equivalence on homs induced by an equivalence of higher
categories. It respects units, composition, and whiskering in both
variables. Its naturality in the marked base includes every $S'\to S$ with
minimal markings. Naturality along $S^\flat\to S^\sharp$ identifies the
restriction from ordinary natural transformations with the inclusion of
cocartesian functors by L, Corollary 4.1.4.3. In particular L, Corollary
4.1.3.30 for **all** $[n]$ already gives the assertion on maps and their
composites for the unenhanced product.

An equivalent prescription requiring only ordinary Gray cylinders and
cartesian products is to test the corrected hom on $K$ by the space of
lax transformations
$$
                     F\times\Delta K\ \Longrightarrow\ G .
$$
Indeed $E\times K\to S$ classifies $F\times\Delta K$. Apply the assertion
on maps and use cartesian currying. The test is natural in $K$ and simultaneous
parameters compose using products. In particular this prescription fixes
all boundaries, including nonconstant ones.

## 2. Where the unenhanced hom differs

Put $P=S\times_{U\times U}O(I,U)$ using $(F,G)$ and evaluation at the two
ends. There are two functors of points
$$
\begin{aligned}
 \operatorname{Map}(K,L(S,U)(F,G))
    &\simeq\operatorname{Map}_{/S}(S\boxtimes K,P),\\
 \operatorname{Map}(K,[E,E']_S)
    &\simeq\operatorname{Map}_{/S}(S\times K,P).
\end{aligned}                                                     \tag{2}
$$
For the first, maps out of $\Sigma K$ with fixed vertices compute a hom.
Use the suspension pushout of L, Proposition 2.3.3.6, collapsing the two
ends of $K\boxtimes I$ separately. Tensor on the left by $S$ and curry
the last $I$. For the second, use the assertion on maps over $S\times K$
for the two pulled-back families. This also gives a direct comparison
by restriction along $S\boxtimes K\to S\times K$.

For constants $F=\Delta A$, $G=\Delta B$, the two homs are therefore
$L(S,[A,B])$ and $[S,[A,B]]$. Take $A=1$, $B=D^2=(f\Rightarrow g)$ and
$S=I$. Each hom has four objects $1_0,1_1,f,g$. In the first there is an
arrow $g\to f$ with identity components, filled by $f\Rightarrow g$.
In the second there is none. In fact the first has **14** arrows and the
second **10**, counted up to equivalence with variable endpoints.
For bottom and top $r,s$ and sides $u,v$ the two tests are
$$
                         su\le vr,\qquad su=vr
$$
in the local posets of $D^2$. There are no identifications to take in these
counts. All component equivalences are identities, and an invertible
square needs an invertible filler. Equivalently the spaces of squares
are discrete by the free square presentations and the absence of
nonidentity equivalences in $D^2$. This rules out even a permutation of
the objects of the hom.

**Dimension check.** A groupoidal $S$ gives no discrepancy in (2), since
both products preserve colimits and agree on the point. Even for arbitrary
$S$ there is no discrepancy if every $G(s)$ is an $(\infty,1)$-category.
Here are details. A mixed cell of positive bidegree in $S\boxtimes K$ has
dimension $d\ge2$ and projects to a degenerate $d$-cell in $S$. In $O(I,U)$
its sides are thus equivalences and its filler is a $(d+1)$-cell of $U$,
a $d$-cell of a hom $[F(s),G(t)]$. This is invertible by the dimension
bound. The arrow and mixed-cell lemmas proved in the companion show that
the image in $P$ is an equivalence and the map factors essentially uniquely
through $S\times K$. The projection constraint survives factorization
by uniqueness. Thus the edge and target height two are minimal in directed
dimension, with terminal source fibre.

## 3. An unmarked arrow with the smallest free nontrivial source piece

Use the diagram $I\to 1$ indexed by a single unmarked arrow. In the order
of the question its oriented colimit is
$$
       S=(I\boxtimes I)\amalg_{I\boxtimes\{1\}}1 .
$$
Indeed mapping out gives the leg on $I$, the vertex, and a lax arrow
from the leg to the constant vertex. We use the forward transport
convention of the question throughout. In the weighted description
the weight on the source is an interval and the weight on the target
is its endpoint, attached at $1$ for this convention.
Write $a:0\to1$ for the bottom edge and $p:0\to2,\ q:1\to2$ for the two
edges to the cone point. The filler is
$$
                             p\ \Longrightarrow\ qa.
$$
This is the free directed triangle. The description by maps out of the
pushout suffices, so no comparison of strict and derived pushouts is needed.

Take $E=S$, $E'=S\times D^2$. A global map is a map $S\to D^2$.
Both transports are identities after change of base. Choose
$$
                      a\mapsto g,\quad p\mapsto f,\quad q\mapsto 1_1.
$$
The generating filler maps to $\alpha:f\Rightarrow g$. The two legs
give $g$ and the vertex $1$. A cartesian comparison with the prescribed
sides would require $f\simeq g$. Thus the actual cone restriction does
not land in the proposed descent data. Forgetting the sides and choosing
another comparison cannot give an equivalence either.

For clarity, the counts with variable legs are as follows.

| Vertex images in order | Directed triangles | Cartesian triangles |
|---|---:|---:|
| $000,111$ together | 2 | 2 |
| $001$ | 3 | 2 |
| $011$ | 3 | 2 |
| Total | 8 | 6 |

For each nonconstant row choose $p$ and $qa$ among $f,g$. One of $q,a$
is an identity. There are three ordered pairs with $p\le qa$ and two
equal pairs. The other vertex assignments are impossible. As in §2 all
these choices are distinct in the core. This disproves 1(b) on objects
of a hom with cartesian comparisons throughout. Keeping both pieces equal
to $I$ and taking the identity transition gives the 14 versus 10 square
as a second version.

The conclusion is independent of a possible convention for opposites
in the weight. With the endpoint attached at $0$, collapse the bottom
edge instead. The directed triangle then tests $su\le v$, and product
gluing tests $su=v$. The choice $s=f,u=1_0,v=g$ separates them, with
the same counts. The constant square needs no choice of collapsed end.

**Size and the role of the index.** Here size is measured by free generating
cells and directed height. The empty and discrete indices give products
of homs. A single unmarked arrow is the first possible index. For an
arrow $A\to B$, the colimit is $(A\boxtimes I)\amalg_A B$. If $A$ is
groupoidal, the cylinder is $A\times I$ and the one-edge collage
calculation applies in families. More explicitly, pullbacks of $E$
preserve this pushout by C, Theorem 4.7.3. Over $A\times I$ its total
space is the ordinary collage of the transport over $A$, computed
pointwise over the space $A$ and then assembled by its groupoid action.
Mapping out of that pushout, also after product with any parameter,
gives exactly the stated cartesian comparison. An empty target piece
forces an empty source. The displayed example uses one generating edge
in $A$ and just a point in $B$.

Conversely, if $A$ has a noninvertible arrow, the base for this single
unmarked transition necessarily has a noninvertible 2-cell. Collapse
the two ends of $A\boxtimes I$ separately and map $B$ constantly to the
second vertex. This gives a map from the pushout to $\Sigma A$. The
mixed cell on the chosen arrow maps to that very arrow in the forward
hom $A$. More generally, if $A$ has only invertible 1-arrows but has a
noninvertible higher cell, the same argument detects its suspension.
Thus a base of height at most one cannot produce the failure for this
index.

For this first index the target height is also minimal. To see this
without a constancy hypothesis, test maps by $F\times\Delta K\Rightarrow G$
as in §1. Since $-\boxtimes I$ preserves the pushout, these are compatible
lax maps on the legs with one square in $L(A,U)$, by associativity of
$\boxtimes$. Its filler is an arrow of
$L(A,U)(F_0\times\Delta K,h^*G_1)$ for $h:A\to B$. By (2) and the
dimension check this is exactly the cartesian comparison if target fibres
have height at most one. The space of such fillers with fixed boundary
is preserved, since (2) is natural and agrees on objects and their
composition. Vary $K$ to obtain the hom statement. In particular
a nontrivial mixed 2-cell in the base, with terminal source fibre and
height-two target, suffices already at the first index. No ordering of
arbitrary presentations by total number of cells is presumed.

## 4. Total spaces and pointwise Kan extensions

**Gluing over the specified oriented base fails.** Keep the triangle of
§3 and take just $1_S:S\to S$. Cartesian gluing would require a map
$I\times I\to S$ with the prescribed legs and sides. There is none,
as witnessed by the functor to $D^2$ in §3. Even allowing a new projection
cannot give the asserted total space. Forgetting to $V$ would give
$(I\times I)\amalg_I1$, with six maps to $D^2$ instead of eight.
For this last argument the forgetful functor creates the pushout and
forgets an over-base product cylinder to the ordinary product cylinder.
This obstruction uses only **point fibres**. In a strict slice the
structure maps of the legs need not even admit a comparison over $S$.
Allowing the projection to vary along the given cone still encounters
the displayed obstruction.

The absolute cartesian-enriched lax colimit of a diagram $F:A\to U$
**is** $\int F$ by (1) with constant target, also L, Example 4.2.3.12
and C, Theorem 3.4.6 with empty marking. Here the base is the index
$A$. C, Remark 3.4.2 and Proposition 3.4.3 distinguish that operation
from taking an oriented colimit of varying bases. Interchanging them is
exactly what fails in the triangle.

**Pointwise left adjoint.** Use the slice $B_{/b}$ classified
contravariantly by $B(-,b)$, formed with $O(I,B)$ and target $b$.
Put $W_b=A\times_B B_{/b}$ and $X=\int_A F$. Then
$$
 (f_!F)(b)\simeq
 (X\times_A W_b)[M_b^{-1}]
 \simeq\int^{a\in A} B(fa,b)\times F(a),                          \tag{3}
$$
where a positive cell belongs to $M_b$ iff its $X$ projection is
distinguished for $X\to A$ **and** its $W_b$ projection is distinguished
for the cartesian fibration $W_b\to A$. This is the marking of the
pullback. Equivalently invert the distinguished lifts in $X\times_A W_b$
over the distinguished cells of $W_b$. A rule looking only at the
$X$ projection would also invert cells internal to the weight.

For the first equality, mark $X$ by its distinguished cells and compose
with $f^\sharp$ to obtain a marked object over $B^\sharp$. Take its
left cartesian replacement there. Mapping from the replacement to a
left cartesian fibration is mapping from the original marked object,
hence by pullback adjunction gives exactly maps of fibrations from $X$
to the restriction. L, Construction 4.1.4.4, supplies the higher adjunction.
L, Construction 3.2.5.19, equation (3.2.5.20), computes the fibre of
this replacement by localizing the marked pullback along the slice at
$b$. The marked slice is the right cartesian representable (dual of L,
§3.2.2 and Corollary 4.1.2.18). Pullback along $f$ gives precisely $M_b$.
This proves the formula in every degree.

Independently, the cartesian enriched coend in (3) exists by
cocompleteness and separate cocontinuity of product. Its universal
property gives the adjunction directly. For $J:B\to U$, take the end
over $b$ of the cartesian hom from the coend to $Jb$. Currying and
interchanging ends gives
$$
 \int_{a\in A}
 \left[F(a),\int_{b\in B}[B(fa,b),Jb]\right]
 \simeq\int_{a\in A}[F(a),J(fa)]
$$
by enriched Yoneda. This also identifies the two formulas naturally
in $b,F$ by uniqueness of the adjoint. For $A=1$ at $0$ in $D^2$,
$W_1=I$, whose distinguished cells over the point are equivalences.
Thus the value is $I\times X$. Taking $X=1$ already detects the error
of inverting all arrows of the comma category.

The companion **Right morphisms and invertible cone comparisons** supplies
the cell lemmas used in §2 and the answer to Question 3. The accompanying
Python check enumerates the finite examples. The general arguments here
are mathematical proofs using the stated results, independent of that
enumeration.

# Round 2, Researcher Response 2: Right morphisms and invertible cone comparisons


## 1. What can be glued

Use the tensor order in which a constant piece $A$ over an unmarked index
$J$ has oriented colimit $A\boxtimes J$. Write
$$
 L(A,Z)=[A,Z]_{\rm lax},\qquad O(K,Z)=[K,Z]_{\rm oplax},
$$
representing maps $A\boxtimes -\to Z$ and $-\boxtimes K\to Z$
respectively. Plain brackets denote the cartesian internal hom.
Call an arrow in $L(A,Z)$ **strong** if it comes from $[A,Z]$.

There are two distinct readings of Question 3.

* **Yes** for compatible local right morphisms with invertible comparisons
  of the given cones, taken in the ambient mapping objects. The precise
  limit and its proof are in §§3–4. All coherences of the comparison
  are strong, including those on higher cells of the weight. The two
  cones being compared can themselves be lax.
* **No** for a diagram made just of right morphism objects with transitions
  or off-diagonal whiskerings inside that class. The comparison need not
  be typed even at a global identity. Nor does checking just the vertex
  values of the edge comparisons suffice for the first reading (§5).

Here is the typing example. Use $A=I$ and the base $A\boxtimes I$.
Take the diagram on its ends constant at $1$ and constant at $I$.
The connecting lax arrow is the identity functor $A\to I$ under
$L(A,U)(\Delta1,\Delta I)\simeq L(A,I)$ (collapse the ends of a
cylinder). On total categories this is the section
$$
             u:A\longrightarrow A\times I,\qquad a\longmapsto(a,a).
$$
Indeed the two vertex values force this section. It takes the generating
distinguished arrow to an arrow with noninvertible fibre component.
Compare the family with itself. The global identity is cocartesian,
and its two restrictions are identities. The required comparison is
$u\simeq u$. Neither endpoint is an object of the right morphism object
from $A$ to $A\times I$ over $A$. Both are objects of the ambient
all-map hom. More generally, even for two transports $u,v$ there is
usually no map from one **diagonal** hom to the next. One must compare
$v r_x$ and $r_y u$ in a common off-diagonal object.

## 2. Two tests for Gray cylinders

We record the details needed to recognize the strong comparisons. Sources
used here are [Loubaton, v2](https://arxiv.org/pdf/2406.05425v2) (L),
[Gepner–Heine, *Oriented Category Theory*](https://arxiv.org/pdf/2510.10504)
(OCT), [*Fibrations in Oriented Category Theory*](https://arxiv.org/pdf/2607.18418)
(Fib), and [*Colimits in Oriented Category Theory*](https://arxiv.org/pdf/2608.02592)
(Col). A mixed cell means evaluation on the top generator of
$D^p\boxtimes D^q$ at the indicated pair of cells. We always test all
faces as well as the top-dimensional inputs.

**Arrow test.** A positive $n$-cell of $O(I,Z)$ or $L(I,Z)$ is an
equivalence iff its endpoint $n$-cells and its mixed $(n+1)$-cell are
equivalences. In dimension one an inverse square forces invertible
sides. Transport along the sides reduces the square to a filler with
identity sides, where the two inverse equations are exactly those for
the filler. Conversely an inverse of the filler and inverse sides give
an inverse by pasting. For the induction use Fib, Corollary 2.3.24.
The hom between arrows $r,s$ in $O(I,Z)$ has two side variables $a,b$
and a connecting arrow $br\to sa$ in the appropriate hom of $Z$.
It is the pullback of the arrow object of that hom along the two
whiskerings. The dual formula holds for $L$. Equivalences in a pullback
are detected on its factors, and the ends of the connecting arrow
are whiskerings of the side variables. The induction on the connecting
factor gives the test, including the original top mixed cell.

Consequently a positive cell of $L(A,Z)$ is invertible iff its values at
vertices of $A$ and all its mixed cells with positive cells of $A$ are
invertible. For a Gray cube iterate the arrow test, obtaining precisely
the tests on atomic faces. For general $A$ use cube density (Fib,
Theorem 2.2.29) and detection of equivalences in limits. For necessity
at a globe restrict along that globe and precompose it with the cube
collapse obtained by repeated suspension, L, Proposition 2.3.3.6.
The top generator goes to the top generator. The proof also works in
the other order.

**Product test.** A map $A\boxtimes T\to Z$ comes from $A\times T$
iff all its positive-positive mixed cells are equivalences. The space
of factorizations is then contractible. Here are details of the
sufficiency, which is stronger than the epimorphism statement alone.

For $T=I$, L, Construction 3.1.2.1 and Proposition 3.1.3.1 give precisely
this localization. For a marked first input $C$, the underlying marked
cylinder construction replaces $D^n\boxtimes I$ by its $n$-truncation
at each marked $n$-cell. Its only top generator is the mixed cell.
Mapping from that truncation asks that this generator become invertible.
Indeed the cylinder pushout of L, Proposition 2.3.1.10, inductively
presents the globe-cylinder by a single top globe attached to an
$n$-categorical boundary. Inverting the top cell replaces that globe
by $D^n$ up to equivalence, and $n$-categories are closed under
colimits in $V$ (Fib, §2.2). Hence this localization is already
the $n$-truncation. Full marking yields $A\times I$.

For general $T$ it suffices to treat globes, by the Segal presentations
of globular sums, density and separate cocontinuity. Uniqueness follows
from OCT, Theorems 4.1.9–10, so the local factorizations glue. Suppose
$T=\Sigma D$ and the assertion holds for $D$. Pull back along
$D\boxtimes I\to\Sigma D$ and curry the last interval. The resulting
map $A\boxtimes D\to O(I,Z)$ has ends independent of $D$. For positive
cells in $A,D$ its mixed cell is an equivalence by the arrow test.
The sides are degenerate and the filler is the mixed cell for the
$A$ input and the suspension of the $D$ input. Thus it factors through
$A\times D$ by induction.

Uncurry to $(A\times D)\boxtimes I\to Z$. Mark the first input by
$A^\sharp\times D^\flat$. For every marked positive cell the interval
filler is invertible. For an $A$-cell at a vertex of $D$ this is the
original hypothesis on a suspended vertex. A general marked $n$-cell
is a pair $(a,1_d)$ up to equivalence. For $n>1$ it is the horizontal
composite of $a$ at the source vertex of $d$ and $1_d$ at the target
vertex of $a$, inserting the required iterated identities. This uses
only componentwise composition in a product. The property of having
invertible filler is closed under these compositions by Fib,
Proposition 4.3.6, with the tensor order reversed by even duality.
For $n=1$ only the vertex case is needed. L, Proposition 3.1.3.2 now
gives the factorization through $A\times(D\boxtimes I)$. The prescribed
ends still factor through $A$, so collapse them separately to obtain
$A\times\Sigma D$. This proves sufficiency. Necessity follows by projection
to the two factors.

**Interchanging one strong direction.** There is a natural equivalence
$$
 L(A,[I,Z])\ \simeq\
 [I,L(A,Z)]_{\text{full on strong arrows}}.                       \tag{4}
$$
To see it, put both objects inside $O(I,L(A,Z))\simeq L(A,O(I,Z))$.
A $T$-point there is a map $A\boxtimes T\boxtimes I\to Z$. On the
left it must be strong between $A\boxtimes T$ and $I$. On the right
it must be strong between $T$ and $I$ in $L(A,Z)$ and between $A$ and
$I$ at vertices of $T$. By the two tests these are exactly the same
conditions. Explicitly, on a pair of parameter cubes in $A,T$, the
first condition tests the interval against every positive atomic face
of their concatenation. The second tests the faces using a positive
$T$-face, including all simultaneous $A$-faces by the equivalence test,
then the remaining faces at $T$-vertices. Atomic tests suffice by
closure under compositions and whiskering (Fib, Proposition 4.3.6)
and generation of cubes by their faces. Passing to the colimits of
cubes proves (4). This argument never permutes two lax directions.

## 3. The limit to take

Let $R_A(F,G)$ be the right morphism object of the question. For each
parameter $K$ put $G^K=O(K,-)G$. We use the following form of the given
right morphism description
$$
 \operatorname{Map}(K,R_A(F,G))
 \simeq \operatorname{Map}_{[A,U]}(F,G^K).                        \tag{5}
$$
The right side is a **space of strong transformations**. To recall why,
the right cotensor in the left-enriched diagram category is pointwise.
For $P=A(x,y)$ transpose
$P\boxtimes O(K,Gx)\boxtimes K\to P\boxtimes Gx\to Gy$.
Currying in the last slot commutes with all the actions on the left,
so currying the enriched naturality diagram gives the cotensor
property. For ordinary $G$ the action factors through
$P\times O(K,Gx)$, using constant $K$-diagrams in $P$ and preservation
of products by $O(K,-)$. Hence $G^K$ is ordinary and Col, Theorem
2.2.70, identifies the underlying mapping space with the displayed one.
In the cylinder description (5) includes the mixed test at **every**
distinguished input, exactly as stipulated in the question. No change
to the definition of $R$ is made here.

Let $W$ be the marked weight of the given oriented colimit, in the order
with piece first. Use $\mathcal C(Z)$ for the **space** of its coherent
cones to $Z$, i.e. the space of weighted maps from $W$ to
$x\mapsto L(\gamma(x),Z)$. Thus $\mathcal C(Z)$ is computed from the
pieces, actions and weight by Col, Definitions 3.3.3–6. In particular
it is natural in $Z$. Denote the given cones by $c_F,c_G$.

Here is a definition of the compatible families, including all their
higher coherences, using no total category over the glued base. For a
$K$-point use the fibre
$$
 \mathcal D(K)=
 \operatorname{fib}_{(c_F,c_{G^K})}
 \left(\mathcal C([I,U])\longrightarrow
                  \mathcal C(U)\times\mathcal C(U)\right),         \tag{6}
$$
where $c_{G^K}$ is obtained by postcomposition of $c_G$ with $O(K,-)$.
To unpack this prescription, a weight slot on a piece $A$ takes values
in $L(A,[I,U])$. By (4) it is a diagram of **strong arrows on that
piece**, with a strong comparison of the two weight diagrams in
$L(A,U)$. In particular the values on the legs are just (5), hence
local right morphisms with parameter $K$. In a slot with weight $T$
the comparison uses $T\times I$ in $L(A,U)$, with the specified ends.
The product test says precisely that every positive weight cell has
invertible comparison. The cone equations also impose the original
action and marking relations. This describes the hom in the compatible
data, including the off-diagonal comparisons. It is important to impose
these relations on entire diagrams. A list of unrelated choices of
fillers for the generating arrows would lose the higher relations.

For example on an unmarked edge $h:A\to B$ write $u:F_0\to h^*F_1$
and $v:G_0\to h^*G_1$ in $L(A,U)$. Choose local $K$-points $r_0,r_1$
by (5). Their extra datum is a path
$$
       O(K,-)(v)\,r_0\ \simeq\ (h^*r_1)\,u
       \quad\text{in the core of }
       L(A,U)(F_0,h^*G_1^K).                                    \tag{7}
$$
This follows either from (4) at $T=I$ or by writing out the pushout
for the base. By the all-map assertion in §1 of the main answer the
core in (7) is just the space of **all** over-$A$ maps into the
corresponding cotensor. Thus the comparison is invertible in the
ambient object even for a lax transition. At $K=1$ it is the ordinary
invertible comparison $v r_0\simeq(h^*r_1)u$. Marking the index arrow
constrains the original cones as well. It does not change the demand
for invertibility of (7).

## 4. Proof and interpretation on total spaces

The representing property of the oriented colimit gives, naturally in $Z$,
$\mathcal C(Z)\simeq\operatorname{Map}(S,Z)$. Apply it at $[I,U]$ and
$U$, then take the fibre in (6). Cartesian closedness gives
$$
 \mathcal D(K)\simeq
 \operatorname{Map}_{[S,U]}(F,G^K)
 \simeq \operatorname{Map}(K,R_S(F,G)).
$$
All maps are restriction maps. For $K'\to K$, restriction of $K$-diagrams
is a strong natural transformation $O(K,-)\to O(K',-)$, by the
constant-parameter action in §3. Postcompose the comparison by it.
This gives exactly restriction of parameters under (5). Thus the
equivalence holds on the representing objects by Yoneda. In particular
a possible failure of invertibility at a higher distinguished input
cannot go undetected by (6).

For precision about the whiskering in (7), write
$V_KY=A\times_{O(K,A)}O(K,Y)$ for the vertical cotensor over $A$.
In the right morphism description given in the question this is a
cocartesian fibration representing $G^K$. Its distinguished cells have
distinguished ends at vertices of $K$ and invertible mixed cells with
positive $K$-cells. For the detailed proofs of these two facts see
*Right morphism objects and fibrewise oplax diagrams*, Response 2,
§§2–4, equations (3)–(10),
<https://github.com/AHartNtkn/CaTTExp/blob/d20609374d39aa7d08112b3c627a9c4b9467b96c/notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md>.
In particular the comparison space in (7) is a path space in the
space of maps $E_0\boxtimes K\to h^*E'_1$ over $A$. The adjunction
here uses the **Gray** parameter on the right.

Here is a check that a possibly noncocartesian transport $v$ in (7)
really acts by postcomposition on those cylinders. Denote by $Y$ the
family over $A\boxtimes I$ classifying the transition, with ends $Y_i$.
Transport is the last end of the lift
$$
                Y_0\boxtimes I\longrightarrow Y
$$
starting at the inclusion, with every cell involving the last generator
distinguished. This follows from Fib, Corollary 4.3.15 applied to the
base cylinder. It is also the transport in L, Construction 4.1.3.14
and Corollary 4.1.3.30. Indeed the representing cylinder for the
source in the adjunction of L, Construction 4.1.3.1, is
$Y_0^\flat\otimes I^\sharp$. Its marked cells involving the interval
are exactly the lift tests, and evaluation at the last vertex gives
the arrow.

Put $P=V_KY_0$. Precompose the lift by evaluation to get
$$
              P\boxtimes K\boxtimes I\longrightarrow Y .
$$
It factors through $P\boxtimes(K\times I)$. In fact a mixed cell of
$K,I$ evaluated in $L(P,Y)$ has invertible values and invertible mixed
cells with $P$. All these cells are distinguished by the lift, and lie
over degeneracies because evaluation is vertical in $K$. Apply the two
tests of §2. Now precompose with
$P\boxtimes I\boxtimes K\to P\boxtimes(K\times I)$ and curry $K$.
This gives the distinguished lift for $V_KY$ starting at $P$.
At vertices of $K$ it is the original lift, and every further mixed cell
with $K$ is invertible by the factorization just proved. Its last end
is $V_Kv$. Thus after uncurrying (7) compares
$v\circ r_0$ with $(h^*r_1)\circ(u\boxtimes 1_K)$, where the $r_i$
now denote the cylinders. This verifies the assertion without assuming
a braiding on the Gray tensor.

## 5. What the higher test detects

Take the unmarked arrow of pieces $I\to1$ and its directed triangle
$p\Rightarrow qa$ from the main answer. Use constant point fibres on
the bottom and the fibre $I=(F\xrightarrow{k}G)$ at the apex. Choose
transport $u:I\to I$ the identity functor, regarded as an all-map
transport from the bottom total category to the pulled-back apex
family. It exists by all-map straightening. In the total category there
are distinguished edges $r:o_0\to F$, $s:o_1\to G$ over $p,q$ and
$a:o_0\to o_1$ over the bottom. There is a distinguished 2-cell
$$
                         b:kr\Longrightarrow sa
$$
over the generating triangle. Indeed the cartesian lift with target
$sa$ precomposes by the component $k$ of the base comparison. This
is the ordinary hom-fibration description, or the lifted cylinder of §4
at the bottom edge.

Let $B$ have one object with endomorphism poset $x<e$, multiplication
minimum and unit $e$. Use constant target $\Sigma B$ and the two
cocartesian maps picking its endpoints. A right 1-cell between them is
a functor from the source total category to $B$ sending distinguished
cells to equivalences, by the suspension quotient. On the bottom choose
$a\mapsto e$, and on the apex choose $k\mapsto x$. Both are allowed
local right cells. The two vertex comparisons can be identities
($r,s\mapsto e$). But the image of $b$ would have to be $x\to e$,
which is not invertible. Equivalently (7) would compare the constant
$e$ edge with the $x$ edge over the entire bottom $I$. They cannot be
equivalent, since the only invertible 1-cell of $B$ is $e$ and $x,e$
are distinct in the poset. Thus the failed higher test is exactly a
failed **whole** comparison. It is not an obstruction to the
invertible-cone descent theorem.

There is a related distinction if “every arrow” refers only to
1-generators of a higher index. Take the constant point diagram over
the unmarked $D^2=(f\Rightarrow g)$, so $S=D^2$. Use the source
classifier $S(0,-)$ and the same target and endpoint maps. The two
fibres of the source are $1,I$. The two transports select $F,G$ and
the 2-generator acts by $k:F\to G$. The choice $k\mapsto x$ again
passes both edge tests, now on the **entire** point pieces. At $K=I$
the part of $O(I,\Sigma B)$ with the prescribed endpoints is $B$
by suspension. Hence the comparison for the 2-generator would identify
$x$ with the identity $e$ in $B$. This is impossible. Formula (6)
includes precisely this higher requirement. It also shows why an
interpretation retaining only strong comparisons on the 1-skeleton
would give an incorrect answer.

The finite enumerations are in `lax-straightening-all-functors-2026-12-22-round2-check.py` (this folder).

## Round 2 verification (2026-12-22, thread "Re-derive DJ and its consequences over L")

The response answers the rewritten prompt (its numbering, Q1(a)/(b), Q2 and Q3, matches). The script was re-run: 14/10, 8/6, 3/2, 2/1/1.

- **Q1(a), on objects of the hom: holds (accepted at citation level).** Loubaton (arXiv:2406.05425v2) Thm 4.1.4.2, read over the minimally marked base, gives all functors over S with cartesian higher cells as the homs of H(S, U) = Hom_⊖(S^♭, U), formed with the *enhanced* Gray product. On maps and their composites it already agrees with the plain Gray product (L Cor. 4.1.3.30). I checked the reading of the markings, but not Loubaton's proofs. Flagged for the independent check.
- **Q1(a), full hom with the plain Gray product: fails (checked).** For constant F = Δ1 and G = ΔD² over S = I, the two homs are Fun^lax(I, D²) and Fun(I, D²). Both have 4 objects. Their arrows are the lax squares su ≤ vr (14) and the commuting squares su = vr (10). The prompt's "maps S ⊠ Dᵏ → U" for higher cells is therefore the wrong diagram side, and Loubaton's enhanced product is the right one. *Dimension check (accepted):* there is no discrepancy if S is a groupoid or every G(s) is an (∞,1)-category.
- **Q1(b): fails, even on objects of the hom (checked by hand).** Index: one unmarked arrow I → 1. Its oriented colimit is the free directed triangle S, with a : 0 → 1, p : 0 → 2, q : 1 → 2 and filler p ⇒ q a. For E = S and E′ = S × D², the map S → D² with a ↦ g, p ↦ f, q ↦ 1 has filler α. Its restriction to the pieces has legs g and 1, and a cartesian comparison would need the naturality square f = g. So the restriction is not cartesian descent data. Counts with variable legs: 8 directed versus 6 cartesian triangles (re-derived by hand). Together with the Gray square, this means neither the Gray nor the cartesian comparison gives all-map descent at a partially lax marking. The obstruction needs a non-invertible cell in a *piece* that is mixed with the index. When the pieces are groupoids, the one-edge collage calculation applies (Response 1 §3, accepted).
- **Q2, total spaces over an oriented base: fails (checked).** Already for the identity fibration of the triangle S, which has point fibres: cartesian gluing would need a map I × I → S with the prescribed legs and sides, and there is none (same witness). **The absolute statement holds:** the cartesian-enriched lax colimit of F : A → U, with base the index A, *is* ∫F (Loubaton Ex. 4.2.3.12; Gepner–Heine 2608.02592 Thm 3.4.6, Rem. 3.4.2, Prop. 3.4.3). What fails is interchanging that with an oriented colimit of varying bases.
- **Kan extensions: holds with the product marking (checked on the example).** (f_!F)(b) ≃ (X ×_A W_b)[M_b⁻¹] ≃ ∫^a B(fa, b) × F(a), where M_b consists of the cells distinguished in *both* projections. Inverting everything the X-projection distinguishes is wrong: for A = 1 at 0 in D² and X = 1, the value at 1 is I, and the wrong rule gives a point. Script: 3 versus 2. The coend argument is standard enriched Yoneda (checked).
- **Q3: holds with strong cone comparisons (checked at the level of the argument).** The limit (6) is the fibre of cones into [I, U] over the cones c_F, c_{G^K}. Its comparisons are strong (cartesian), invertible in the core of the ambient all-map hom, including along higher cells of the weight. The proof is the oriented colimit's representing property plus cartesian closedness. It uses the arrow and product tests (§2) and the interchange (4). I checked (5), (6), (7) and the §4 transport check against the earlier round's (3)–(10). The §5 examples (re-derived by hand) show that checking only vertex values, or only the 1-skeleton of the weight, is not enough. *Also:* comparisons typed within the right morphism objects alone need not even be defined (§1, the section u : A → A × I).

**What this settles for the project.**
1. **G (spec §9.4), the absolute form, is true for all fibres** if "lax colimit" is read with the *cartesian* enrichment: the total space of the glued fibration over ⟦Γ⟧ is the cartesian collage (A × I) ⊔ B along each edge. The Gray lax colimit is a different object (the Gray square). The earlier restriction "groupoid fibres only" was to the Gray reading. The cartesian collage is a pushout of products, so the kernel can form it (L-×).
2. **Varying bases fail.** Relative G₁-tot and the G⁺ total-space formula (base pieces B_e ⊗ ⟦D¹⟧) fail when a base piece is not a groupoid, *even for point fibres*. The earlier note "holds when the fibres C_v are groupoids" was wrong: the condition must be on the bases B_e (and the fibres, for the Gray reading).
3. **DESC_{k+1} at a partially lax μ for cocartesian θ: holds at every k.** This holds provided Desc^μ's cells are read as (6), with whole comparisons invertible, including along every positive-dimensional unmarked variable. The spec's restriction clause already says this. It was unsourced for k ≥ 1 and is now sourced (Q3).
4. **No stronger all-map DESC rule is available.** Both Gray and cartesian comparisons fail (Gray square; triangle). The form that might work would mix the enhanced product's directions: lax where pieces mix with the index, cartesian in the fibre direction. That is open, and no use in the project needs it.
5. **§9.7 Kan extensions:** the pointwise formula holds for every index, with the product marking.
6. **F11c (G_k)** holds on cocartesian maps and their cells at every height (3). It fails for all maps by (4), since the base A ⊠ ⟦Dᵏ⟧ mixes the piece A with the index.

*Independent check requested from the checker thread (2026-12-22).*
