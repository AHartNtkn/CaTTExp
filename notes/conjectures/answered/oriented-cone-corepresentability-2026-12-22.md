# Corepresenting families of lax cones in oriented categories

## Setting and notation

- **Cat_(∞,ω)** is the ∞-category of (∞,ω)-categories, in the coinductively complete theory. **⊗** is Campion's Gray tensor product on it (arXiv 2311.00205, Theorem A). It is biclosed, preserves colimits in each variable, and agrees with the Steiner tensor on strongly loop-free Steiner complexes (Cor. 3.5). Orientation: in D¹ ⊗ D¹ the source of the 2-cell traverses the second factor first (Ara–Maltsiniotis; Gepner–Heine's ⊠). Fun^oplax(B, −) is the right adjoint of (−) ⊗ B.
- **𝒪** is the ∞-category of oriented categories of Gepner and Heine (*Oriented Category Theory*, arXiv 2510.10504). Informally, an oriented category X has objects, hom (∞,ω)-categories X(a, b), and composition X(a, b) ⊗ X(b, c) → X(a, c) along the Gray tensor, not the cartesian product. Cat_(∞,ω) embeds in 𝒪 (as the oriented categories satisfying a strict interchange law). The inclusion does not preserve pushouts: gluing two copies of the suspension Σ[1] end to end gives far hom [1] × [1] in Cat_(∞,ω) but [1] ⊗ [1] in 𝒪.
- **∞Cat**, Cat_(∞,ω) regarded as an oriented category through its lax (Gray) self-enrichment: the hom from A to B is Fun^oplax(A, B), or the lax variant. Fix the convention that makes the cotensor below correct.
- A **finite computad** A is a finite cell complex: generators attached one at a time along boundary spheres. A has a free oriented category Free_𝒪(A), built by the corresponding iterated pushouts in 𝒪.
- A **strongly loop-free Steiner complex** S (for example a globe Dⁿ, the composable pair D¹ ∨ D¹, a globular sum Dⁿ ∨_j Dⁿ, or any Gray product of these) has a free strict ω-category ν(S), which is also its free (∞,ω)-category. A **strict map** u : S → S′ means a strict functor ν(S) → ν(S′). It may send generators to composites, for example D¹ → D¹ ∨ D¹, i ↦ a ∗₀ b.

**Lax cones.** Let X be an oriented category, c an object of X and D : Free_𝒪(A) → X a functor. Suppose the representable X(c, −) is a functor of oriented categories into ∞Cat (this is part of the question). Then the composite X(c, D−) is an ∞Cat-valued diagram, and we write LaxCone_X(c, D) for its lax limit in ∞Cat. Concretely, it is built by cell attachment: one pullback L_{j−1} ×_{Fun^oplax(∂Dᵏ, H)} Fun^oplax(Dᵏ, H) per generator of A of dimension k, with H = X(c, D b). An n-cell of LaxCone_X(c, D) is then an "n-transfor of lax cones": per generator of dimension k, a map Dⁿ ⊗ Dᵏ → H with prescribed restriction to Dⁿ ⊗ ∂Dᵏ.

**The presentation.** For S as above, A a finite computad and c a fresh object, the cellular **relative Gray join** Tr_S(A; c) is the following computad, written here as an (augmented) chain complex. Take S ⊗ (c ⋆ A), with ⋆ the Steiner join, relative to the fixed part F = {c} ⊔ A: the cells e ⊗ x with e positive-dimensional and x ∈ F are killed, and the cells v ⊗ x for vertices v of S and x ∈ F are identified with x. Its generators are F together with one block {e ⊗ (c ⋆ t) : e a basis cell of S} for each generator t of A. (When A's boundaries are composite, the block's boundaries are composites in the free algebra, but the block structure is the same.) For S = D⁰ this is the cone computad. For S = Dⁿ its maps into a target are n-transfors between two cones. For S = D¹ ∨ D¹ they are two composable transfors.

## What is known

1. **The (∞,ω) case.** If one computes in Cat_(∞,ω) instead of 𝒪, the free (∞,ω)-category on Tr_S(A; c) is the pushout (S ⊗ Y) ⊔_{S ⊗ Y_F} Y_F, with Y the free (∞,ω)-category on c ⋆ A and Y_F the one on F. The proof is cellular induction on the generators of A: ⊗ preserves pushouts, and the local pieces S ⊗ (c ⋆ Dᵐ) relative to {c} ⊔ Dᵐ are strongly loop-free Steiner, hence homotopical (Campion 2311.00200). This expression is functorial in strict maps S → S′. It is not the right answer in 𝒪, because the interchanger of a component e ⊗ (c ⋆ x) with a 2-cell of A must not be invertible.
2. **Representability for diagrams in ∞Cat.** For D : Free(A) → ∞Cat, the cell-attachment lax limit L satisfies: the (∞,ω)-category of maps from an object c into L is LaxCone(c, D), and its n-cells are exactly the maps out of the free object on the cellular presentation Tr_{Dⁿ}(A; c). The ingredients are mixed currying, Fun^oplax(B, Fun^oplax(C, Z)) ≃ Fun^oplax(C ⊗ B, Z) by associativity of ⊗ (Gepner–Heine Notation 3.1.3), and the fact that representables preserve limits.
3. **Models.** Oriented categories are presented by a model structure on algebras for a globular coherator whose composition is Gray-oriented. That model structure is cofibrantly generated, every object is fibrant, and free algebras on finite computads are cofibrant, with cellular attachments homotopy pushouts. Its homotopy theory is 𝒪.
4. **Enriched Yoneda (possibly relevant).** Gepner–Heine, *Colimits in Oriented Category Theory* (arXiv 2608.02592), give an enriched Yoneda embedding and lemma for V-enriched ∞-categories (Thm 2.1.15, Lemma 2.1.16), treat oriented categories as Gray-enriched, and show C ⊠ D is the oriented colimit of the constant functor D → ∞Cat at C (Thm 4.3.7). Whether this yields Q1 directly, in particular the naturality in strict maps of S that send generators to composites, is not known to us.
5. **Invertibility.** For every (∞,ω)-category X, X ⊗ (Dⁿ → ℰⁿ) is the localization of X ⊗ Dⁿ at the atoms x ⊗ τₙ, where ℰⁿ is the walking n-equivalence. The same holds in the other variable.

## Questions

**Q1 (main).** For every finite computad A, every strongly loop-free Steiner complex S and every oriented category X, is there an equivalence of spaces

  Map_𝒪(Free_𝒪 Tr_S(A; c), X) ≃ { (c, D, φ) : c an object of X, D : Free_𝒪(A) → X, φ : S → LaxCone_X(c, D) in Cat_(∞,ω) },

natural in X and natural in strict maps u : S → S′? On the right-hand side u acts by precomposition. The equivalence should also be compatible with restriction to subcomplexes T ⊆ S. Equivalently: does the functor X ↦ {(c, D, φ)} send X to a space corepresented by Free_𝒪 Tr_S(A; c), functorially in S? Part of the question is whether X(c, −) is a functor of oriented categories into ∞Cat, i.e. an enriched Yoneda lemma for oriented categories. If Q1 fails, give a counterexample, and say which structure on S (for example, only maps sending generators to generators, or only cubes) restores it.

**Q2.** Is there a tensoring of 𝒪 over Cat_(∞,ω), (S, Z) ↦ S ⊛ Z, with Map_𝒪(S ⊛ Z, X) ≃ Map_{Cat_(∞,ω)}(S, Fun_𝒪(Z, X)) for a suitable (lax) functor (∞,ω)-category Fun_𝒪(Z, X)? If so, is Free_𝒪 Tr_S(A; c) the relative tensor S ⊛ Free_𝒪(c ⋆ A) ⊔_{S ⊛ Free_𝒪(F)} Free_𝒪(F), and does Q1 follow?

**Q3 (fallback).** Q1 for A a globular pasting diagram, or for A of dimension ≤ 2, with S ∈ {D¹, D¹ ∨ D¹}.

A proof, a counterexample, or a published reference settles a question.


# Researcher Response 1: families of oriented cones via the outgoing homs of the apex (Q1, Q3)


**Q1 and Q3 have affirmative answers.** Write $V=(\mathrm{Cat}_{(\infty,\omega)},\otimes)$ with coinductive completeness and $B=\mathrm{Free}_{\mathcal O}(A)$. Form the ordinary one-apex cone in oriented categories,

$$
 C=\mathrm{Free}_{\mathcal O}(c\star A),\qquad W(b)=C(c,b).
$$

The corepresenting object for a parameter $S$ has the following homs.

| From | To | Hom in the family object |
|---|---|---|
| $a\in B$ | $b\in B$ | $B(a,b)$ |
| $c$ | $b\in B$ | $S\otimes W(b)$ |
| $a\in B$ | $c$ | $\varnothing$ |
| $c$ | $c$ | $\mathbf1$ |

On the second row the action of $B$ is $1_S\otimes\mathrm{composition}$, with associators understood. A parameter map $u$ acts there by $u\otimes1$. This makes sense for every small $S$ in $V$. The Steiner hypothesis enters when identifying this object with the specified computad.

The proof below includes that identification. The distinction matters because the list of generators and the abelianized differential alone do not determine an oriented computad. The companion **Oriented cones and the global tensor question** answers Q2.

## 1. Conventions and representables

Use execution order $X(a,b)\otimes X(b,d)\to X(a,d)$. Put

$$
 [K,H]_\ell=\mathrm{Fun}^{\mathrm{lax}}(K,H),\qquad
 [K,H]_r=\mathrm{Fun}^{\mathrm{oplax}}(K,H).
$$

They are right adjoint to $K\otimes-$ and $-\otimes K$, respectively. The oriented self-enrichment uses $[K,H]_\ell$. The cotensor in the question uses $[K,H]_r$. In particular currying twice on the right with outer argument $P$ and inner argument $Q$ gives $[P\otimes Q,H]_r$, as is seen by testing with $T\otimes P\otimes Q$.

For $x\in X$, transpose composition to obtain

$$
 X(a,b)\longrightarrow [X(x,a),X(x,b)]_\ell .
$$

These maps define an oriented functor. Indeed the strings starting at $x$ give all the right module operations

$$
 X(x,a_0)\otimes X(a_0,a_1)\otimes\cdots\otimes X(a_{r-1},a_r)
 \longrightarrow X(x,a_r).
$$

Their substitution and unit coherences are restrictions of those of $X$. Adjunction transports the entire system to the functor coherences. In particular for $D:B\to X$ we have a right module $H=H_{x,D}$, with $H(b)=X(x,Db)$. Here “right” refers to the side on which the next hom acts. In presheaf notation these are presheaves on the enriched opposite of $B$, with the corresponding reversal of the enriching tensor.

These conventions use Gepner–Heine, *Oriented Category Theory*, Notation 3.1.3, Remark 3.2.3 and Example 3.2.6, <https://arxiv.org/pdf/2510.10504>. The displayed order in Remark 3.2.3 fixes the order used here throughout. All limits, colimits, fibres and mapping spaces below are derived.

## 2. An outgoing module and its collage

Let $\mathcal M_B$ be the category of right modules just described. It has pointwise colimits and a left action $P\otimes M$ computed pointwise. Indeed the operations on a colimit are induced by those on the diagram since tensoring with each string of homs preserves colimits. The same argument applies to all the coherences. The action uses associativity, with no permutation of factors.

Write $R_b=B(b,-)$. The free module at $b$ on $K$ is $K\otimes R_b$, since

$$
 \mathrm{Map}_{\mathcal M_B}(K\otimes R_b,H)
 \simeq \mathrm{Map}_V(K,H(b)).                                      \tag{1}
$$

Restrict at the unit of $b$ in one direction. In the other direction extend $K\to H(b)$ by the action on $K\otimes B(b,d)$. The two composites are homotopic to the identities by the unit and module axioms. This is enriched Yoneda with parameters. For the general theory see Gepner–Heine, *Colimits in Oriented Category Theory*, Theorems 2.1.13, 2.1.15 and Lemma 2.1.16, applied with opposites as above, <https://arxiv.org/pdf/2608.02592>. These are general enrichment results, so we use them with the monoidal base of the question.

For $M\in\mathcal M_B$ let $J(M)$ be the **collage**, the table above with $M(b)$ in the second row. Set $F=\{c\}\amalg B$. Restriction to $F$ has fibre

$$
 \mathrm{Map}_{\mathcal O}(J(M),X)_{(x,D)}
 \simeq \mathrm{Map}_{\mathcal M_B}(M,H_{x,D}).                         \tag{2}
$$

To verify (2), partition the composable strings by their object colours. Strings in $B$ carry $D$. Constant strings at $c$ carry the unit. A string returning to $c$ from $B$ has initial tensor. Every remaining string, after unit insertions, has exactly one factor $M(a_0)$ followed by a string of $B$-homs. On these strings the functor structure and all its compatibilities are precisely those of a module map. This partitions the operations, their substitutions and degeneracies, hence also describes the space of coherent choices. There are no equivalences between $c$ and $B$ in the source. The calculation allows $x$ to coincide with a value of $D$ in the target.

In particular $J$ takes module colimits to colimits **under $F$**, by (2). It takes the initial module to $F$. Attaching $K\otimes R_b$ along $K_0\otimes R_b$ amounts to attaching the bipointed suspension $\Sigma K$ along $\Sigma K_0$ at $(c,b)$. This follows by testing both pushouts using (1), (2) and the suspension adjunction (*Oriented Category Theory*, Corollary 2.2.6). It includes $K_0=\varnothing$, when the suspension consists of the two endpoints.

## 3. Read the cone cells in a single hom

Build all of $F$ first. This reorders independent pushouts since the $A$-cells have no cone cells in their boundaries. List the generators $t_j$ of $A$ in attachment order. For a $k$-generator with final object $b$ (itself for $k=0$), its cone generator $p_t$ is a $k$-cell in the hom from $c$ to $b$. Write $W_0=0$. If the preceding stage is $J(W_{j-1})$, the **actual attaching sphere** of $p_t$ is a map

$$
 d_t:\partial D^k\longrightarrow W_{j-1}(b).
$$

It includes all whiskerings, composites and chosen coherences. For example, writing products in execution order and using a dot for composition inside a hom,

$$
 p_f:p_y\to p_x f,\qquad
 p_\alpha:p_g\to p_f\cdot(p_x\alpha)
 \quad(f,g:x\to y,\ \alpha:f\Rightarrow g).
$$

By (1) use $d_t$ to form

$$
 W_j=W_{j-1}
 \amalg_{\partial D^k\otimes R_b}(D^k\otimes R_b).                    \tag{3}
$$

The suspension calculation proves inductively that the stage is $J(W_j)$. In particular $C\simeq J(W_N)$ under $F$, so $W_N=W$ up to the canonical equivalence. This argument uses the cone computad given in the question. It works for any chosen cone attaching terms, including ones with repeated variables or identities, provided the same terms are used in the cone limit.

## 4. Check the relative Gray presentation

Here is the cellular comparison in detail. For an attaching term in a hom out of $c$, its relative Gray lift over $S$ is obtained by taking the Gray cylinder of the term, with the suffix in $B$ fixed. In the preceding collage the resulting sphere is

$$
 S\otimes\partial D^k
   \xrightarrow{\,1_S\otimes d_t\,} S\otimes W_{j-1}(b).               \tag{4}
$$

There are two points to check about this formula.

**Terms.** The lift of a previous characteristic disk $q:D^i\to W_{j-1}(a)$ uses the cells of $S\otimes D^i$. A fixed suffix $v:K\to B(a,b)$ is used by the pasting

$$
 (S\otimes D^i)\otimes K
 \xrightarrow{(1\otimes q)\otimes v}
 (S\otimes W_{j-1}(a))\otimes B(a,b)
 \longrightarrow S\otimes W_{j-1}(b).
$$

After reassociation this is $1_S$ tensored with the original pasting. A string of fixed suffixes works by the same associator. Inside one hom, a composite specified by a map $D^i\to P$ into a pasting shape and a labelling $P\to W_{j-1}(a)$ lifts by

$$
 S\otimes D^i\longrightarrow S\otimes P\longrightarrow S\otimes W_{j-1}(a).
$$

Indeed tensor preserves the gluing of $P$, and precomposition with the tensored characteristic map computes its Gray composite. This applies also to a specified coherence disk and to maps of attaching shapes. Units use the tensor of the collapse. There is just one moving input along each string of object-level composition by the colour calculation in (2). These rules therefore compute the lift by substitution, including when a boundary uses a composite in $A$. Equivalently, the maps

$$
 W_{j-1}(a)\longrightarrow [S,S\otimes W_{j-1}(a)]_\ell
$$

adjoint to the identities form a module map by the suffix calculation. Together with $c\mapsto S$ and $a\mapsto S\otimes W_{j-1}(a)$ they define an oriented functor from the preceding collage to the self-enrichment of $V$. Evaluating any boundary under this functor and uncurrying gives (4), with its coherences. This is a way of performing the entire substitution at once.

In particular restriction to a basis disk $e:D^r\to S$ uses $e\otimes d_t$. If a face of $e$ is a composite, its restriction is computed by the composite characteristic map in $V$. This checks the cell-by-cell lift without assuming that a composite has already been defined in the category of cone families. The only Gray operations used so far are inside $V$.

**A test for the attaching terms using the known globe case.** One can also check the identification with the specified transfor lifts in the question's known result 2. In the preceding family stage $Y=J(S\otimes W_{j-1})$, apply

$$
 Y\longrightarrow V,\qquad z\longmapsto Y(c,z).
$$

This sends $c$ to $\mathbf1$. On each hom out of $c$ it is the equivalence $Y(c,b)\to[\mathbf1,Y(c,b)]_\ell$ by the unit law. Thus it detects the entire attaching diagram there, even relative to previously fixed faces. The resulting base diagram is $a\mapsto S\otimes W_{j-1}(a)$. It has an earlier partial cone with apex $S$ by the functor of the preceding paragraph. Precompose that cone with the $r$-cell $e$ in $[\mathbf1,S]_\ell$. On a component $q$ this gives $e\otimes q$, by evaluation in the self-enrichment. These are exactly the labels of the earlier blocks restricted to this disk. On the boundary it gives $e\otimes d_t$ by the same evaluation. The globe description of transfors in $V$ therefore checks the lifted sphere on this disk. All face identifications here come from restricting the **one** evaluation map (4). Merely choosing unrelated equivalences on individual globes would not justify the gluing.

**Cells.** By separate cocontinuity the result of tensoring (3) on the left is the attachment

$$
 S\otimes W_j \simeq (S\otimes W_{j-1})
 \amalg_{(S\otimes\partial D^k)\otimes R_b}
              (S\otimes D^k)\otimes R_b .                              \tag{5}
$$

By (1) its attaching map is just (4). For a strong Steiner parameter the relative pair
$(S\otimes D^k,S\otimes\partial D^k)$ in $V$ is cellular with one new atom $e\otimes\tau_k$ of degree $|e|+k$ for each basis element $e$. Indeed the product basis has exactly these elements outside the face subcomplex. The product and face inclusion are computed by the strong Steiner tensor and its homotopical cellular presentation. See Campion, *The Gray tensor product of $(\infty,n)$-categories*, Example 3.2, Corollaries 3.5 and 3.15, <https://arxiv.org/pdf/2311.00205>, and *An $(\infty,n)$-categorical pasting theorem*, Theorems B and C, <https://arxiv.org/pdf/2311.00200>. For an infinite basis take the filtered union of finite face-closed subsets. Each atom has finite iterated boundary support. The cellular colimit computes the given free object by its universal property.

Applying $J$ suspends each such attachment once. The new generators thus have precisely degree $1+|e|+k$, with boundaries given by the faces in $S$ and the lifted sphere (4). The fixed part is attached once. For a sign check, in the relative chains, for $k>0$,

$$
 \partial(e\otimes p_t)=(\partial e)\otimes p_t
       +(-1)^{|e|}\bigl(\epsilon(e)t-e\otimes p_{\partial t}\bigr),
$$

where $\epsilon$ is one on vertices and zero in positive degrees. For an object $t$ the parenthesis is $\epsilon(e)(t-c)$. The minus on the cone boundary is already in $p_t$. Suspending the hom disk introduces no reversal of its two faces. This is the differential of the relative join.

For instance with $S=[1]$ and moving leg $m_x:p_x^-\to p_x^+$, the lift of $p_x\alpha$ includes the cell

$$
 (p_x^-\alpha)\cdot(m_x g)\ \Longrightarrow\
 (m_x f)\cdot(p_x^+\alpha).
$$

It comes from applying the action to $m_x\otimes\alpha$. Its direction follows from traversing the second factor first. Take $X=\Sigma[1]\vee\Sigma[1]$ and use the generating cells of the two adjacent homs for $m_x$ and $\alpha$. In the far hom $[1]\otimes[1]$ the displayed cell is the generating square, with no reverse. This can occur in a family of cones over the second suspension. At $y$ take the moving leg $m_x f$, take the comparison for $f$ to be the identity, that for $g$ to be the action on $[1]\otimes\alpha$, and the comparison for $\alpha$ to be the identity on that square. Thus the check of (4) contains information invisible in the differential.

This proves, stage by stage under $F$,

$$
 \boxed{\ \mathrm{Free}_{\mathcal O}\mathrm{Tr}_S(A;c)
          \simeq J(S\otimes W).\ }                                    \tag{6}
$$

Here “relative Gray join” uses the Gray lifts of the actual cone boundaries, as spelled out above. If only a chain complex is supplied, (4) specifies the missing attaching-map convention. An assertion for arbitrary replacements of the attaching pastings having the same signed counts would be ill-posed. In particular the proof never infers equality of oriented terms from equality after cartesian interchange.

## 5. Identify the represented object

Fix $(x,D)$ and put $H=H_{x,D}$. Define $L_0=\mathbf1$. Inductively suppose $L_{j-1}$ represents

$$
 P\longmapsto \mathrm{Map}_{\mathcal M_B}(P\otimes W_{j-1},H).
$$

Let $\lambda:L_{j-1}\otimes W_{j-1}\to H$ correspond to the identity. The boundary for the next pullback is the transpose of

$$
 L_{j-1}\otimes\partial D^k
 \xrightarrow{\,1\otimes d_t\,}L_{j-1}\otimes W_{j-1}(b)
 \xrightarrow{\,\lambda_b\,}H(b).
$$

This evaluates the specified cone boundary at the universal earlier components. Form

$$
 L_j=L_{j-1}\times_{[\partial D^k,H(b)]_r}[D^k,H(b)]_r .              \tag{7}
$$

Mapping $P$ into (7) gives exactly the space of a previous module map together with an extension on $P\otimes D^k$ of its restriction along $1_P\otimes d_t$, including the boundary identification. By (1) and (5) this is
$\mathrm{Map}_{\mathcal M_B}(P\otimes W_j,H)$. For $k=0$ we get the product with $H(b)$. Thus $L_N$ is the question's cell-attachment lax limit, including its attaching arrows.

Combining (6), (2) and (7) gives

$$
 \mathrm{Map}_{\mathcal O}(\mathrm{Free}_{\mathcal O}\mathrm{Tr}_S(A;c),X)
 \simeq
 \int_{(x,D)\in\mathrm{Map}_{\mathcal O}(F,X)}
       \mathrm{Map}_V(S,\mathrm{LaxCone}_X(x,D)).
$$

The integral denotes the total space of the family. Equation (2) is a calculation over the base space and respects transport in it. Postcomposition $X\to X'$ induces the module map on each $H$ by applying the functor to homs. This proves naturality in $X$, including variation of the apex and diagram.

## 6. Naturality and the fallback cases

The functor on parameters is the composite $S\mapsto S\otimes W\mapsto J(S\otimes W)$. Precomposing a module map with $u\otimes1_W$ corresponds in (7) to precomposing the classifying map with $u$. Associativity, units and higher compatibilities follow in the functor category. No choice of a strict expression for $u(e)$ is involved. For inclusions $T\subseteq S$, (4) restricts to the same sphere and (5) to the corresponding subcollection of atoms. Hence (6) identifies these maps with the cellular inclusions simultaneously. This gives naturality in the infinity category. A strictly functorial system of syntactic representatives is a different requirement.

At a point one recovers $C$. At the empty parameter the object is $F$. At a composable pair the object is the pushout of two interval objects over $C$ under $F$, because both functors in the composite preserve colimits there. The long-edge inclusion $[1]\to[2]$ gives composition on represented families by restriction, and the collapse $[1]\to[0]$ gives identities. In particular Q3 holds, with no further restriction on $A$.


# Researcher Response 2: oriented cones and the global tensor question (Q2)


**Q2.** A tensoring satisfying the displayed mapping-space adjunction exists. One can use the $(\infty,1)$-category of enriched functors and enriched natural transformations. **The proposed relative formula fails.** In fact no tensoring preserving the pushout of a composable pair in its second variable can give the formula naturally in the parameter. The same obstruction applies to a lax functor category with the usual transformations out of a point, even without postulating preservation of pushouts. It already occurs for a one-object discrete diagram.

Write $V=(\mathrm{Cat}_{(\infty,\omega)},\otimes)$, $\mathcal O$ for categories enriched in it with composition in execution order, $*$ for the point and $I=[1]$. All pushouts are infinity-categorical. A tensoring here is a unital associative left action with the adjunction in Q2.

## 1. The adjunction alone

Let $i:\mathrm{Cat}_\infty\to V$ include $(\infty,1)$-categories and let $\tau_1\dashv i$ invert the cells above dimension one. Then

$$
 \tau_1(P\otimes Q)\simeq\tau_1 P\times\tau_1 Q .
$$

For detail, the localization inherits a separately cocontinuous tensor by Campion, *The Gray tensor product of $(\infty,n)$-categories*, Theorem 3.14 and Corollary 3.15, <https://arxiv.org/pdf/2311.00205>. Both reflections from the common flagged theory factor to give the stated monoidal localization from the coinductive theory to level one. The comparison to the cartesian product is induced by the two projections. It suffices by separate cocontinuity to test the point and interval, which generate $\mathrm{Cat}_\infty$ under colimits by the spine pushouts and simplicial density. Only the pair $(I,I)$ needs checking. A map out of the Gray square into an $(\infty,1)$-category specifies four edges and a path between the composites. That is exactly a coherent square, since the diagonal and the two triangle identifications with that diagonal give the same space of choices. The projections thus identify the reflected tensor with the cartesian one, coherently by the product property.

Let $\mathcal F(Z,X)$ be the $(\infty,1)$-category of enriched functors and enriched natural transformations. There are ordinary category tensors $K\odot Z$ satisfying

$$
 \mathrm{Map}_{\mathcal O}(K\odot Z,X)
 \simeq \mathrm{Map}_{\mathrm{Cat}_\infty}(K,\mathcal F(Z,X)).
$$

Use Gepner–Heine, *Oriented Category Theory*, Notation 2.1.11, Theorem 2.1.12 and Corollary 2.1.24, <https://arxiv.org/pdf/2510.10504>. In the external product take the enriching categories to be spaces and the Gray base, in that order for right enrichment. Spaces are the unit for the tensor of presentable categories. The external product of $K$ with $Z$ has homs the copowers of $Z(z,z')$ by $K(k,k')$, with univalent completion understood. The functor-category equivalence gives the displayed adjunction on cores. Iteration gives the action law by the product of the two indexing spaces of each copower.

Consequently one answer to the first part is

$$
 S\circledast Z=(\tau_1 S)\odot Z,\qquad
 \mathrm{Fun}_{\mathcal O}(Z,X)=i\,\mathcal F(Z,X).
$$

This has the requested adjunction by $\tau_1\dashv i$. Its transformations have invertible naturality comparisons. In this example the relative interval on an arrow has only equivalences between the two arrows with fixed endpoints. Indeed naturality with identity vertical components identifies the two horizontal arrows by an equivalence in the hom. The desired $\Sigma I$ has a freely directed arrow there. For instance the identity labelling into $\Sigma I$ with its distinct parallel arrows cannot come from such a natural transformation.

## 2. Why a lax choice cannot give the relative formula

For a map $E\to Z$ put

$$
 R_S(Z,E)=(S\circledast Z)\amalg_{S\circledast E}E ,
$$

using $S\to *$. The formula for $A=*$ alone would give, under the endpoints and naturally in $S$,

$$
 R_S(I,\partial I)\simeq\Sigma S.                                     \tag{1}
$$

Here $\Sigma$ is the oriented suspension. The cone of a point is an arrow, and its only moving hom is freely generated by the cells of $S$.

Suppose $S\circledast-$ preserves the pushout $I\amalg_* I=[2]$ for the parameters used below. It automatically preserves coproducts of points. Indeed, for a discrete set $K$ of points, $K\circledast *$ is their coproduct in $\mathcal O$ since $-\circledast *$ is a left adjoint. Thus

$$
 S\circledast(K\circledast *)\simeq(S\otimes K)\circledast *
 \simeq\coprod_K(S\circledast *).
$$

In particular this works for two and three points, with their specified inclusions. Form the pushout of pairs consisting of two copies of $(I,\partial I)$ glued along $(*,*)$ at the common endpoint. Applying $R_S$ preserves this pushout by the preceding observations and commutation of colimits. Since $R_S(*,*)=*$, (1) gives

$$
 Q_S=R_S([2],\{0,1,2\})\simeq\Sigma S\vee\Sigma S.
$$

The wedge has far hom $S\otimes S$ by the free composable-string calculation, or *Oriented Category Theory*, Corollary 2.2.8.

The long edge $I\to[2]$ therefore induces

$$
 \Sigma S\simeq R_S(I,\partial I)\longrightarrow Q_S
                \simeq\Sigma S\vee\Sigma S .
$$

On the far hom we get a natural map

$$
                         \delta_S:S\longrightarrow S\otimes S.          \tag{2}
$$

At $*$ it is the unique map of points. By naturality with all vertices it takes $s$ to $(s,s)$. We need no assumption about a counit for (2).

### The obstruction on two intervals

In $I\otimes I$ the image of the edge must be one of the two paths from $(0,0)$ to $(1,1)$. Call the coordinate steps $H,V$. The two possibilities $HV,VH$ are joined by a directed square cell and are inequivalent. Similarly in $[2]\otimes[2]$ monotone paths with different unit-step words are inequivalent. To see this directly, expand each long step into unit steps. The only generating 2-cells are the four unit squares, each exchanging $VH$ for $HV$. Each exchange strictly decreases the number of vertical steps preceding horizontal steps, also in any surrounding path. Thus there is no nonidentity invertible 2-cell. These strict calculations compute the Gray products in $V$ by the strong Steiner comparison (Campion, Example 3.2 and Corollary 3.5).

Naturality for the two short edges and functoriality of $\delta_{[2]}$ force the middle column below. Naturality for the long edge itself forces the last column.

| Image in the unit square | By composing the short edges | By mapping the single square |
|---|---|---|
| $HV$ | $HVHV$ | $HHVV$ |
| $VH$ | $VHVH$ | $VVHH$ |

Neither row agrees even up to equivalence. This contradicts (2). The argument uses only $*,I,[2]$ and strict maps between them, including the composite edge. It therefore applies to a relative formula intended to give precisely the naturality in Q1.

### Why the pushout hypothesis holds for lax functor categories

For a usual lax or oplax transformation between functors from a point, its component is an arrow of $X$, and every arrow occurs. If evaluation on the point identifies the space of transformations with the space of arrows, then $I\circledast *\simeq I$ under the endpoints by Yoneda. Even the following weaker facts suffice.

* The universal transformation at a point has a component from its source to its target.
* There is a transformation at a point in $I$ from $0$ to $1$.

Let $E=I\circledast *$ with its two distinguished objects. The first fact gives $I\to E$ by taking the component of the transformation classified by the identity of $E$. The second gives $E\to I$ by the adjunction. These are bipointed and the composite on $I$ is the identity. Hence the span $I\leftarrow *\to I$ with consecutive endpoints is a retract of $E\leftarrow *\to E$.

For the latter span the pushout is $[2]\circledast *$ since $-\circledast *$ is a left adjoint. Applying $S\circledast-$ to that diagram preserves its pushout, by associativity and cocontinuity of $(S\otimes-)\circledast *$. The pushout comparison for the interval span is a retract of this equivalence. This proves the hypothesis used above. The same reasoning with the order reversed covers the opposite action convention.

Thus the adjunction by itself admits ordinary functor categories. Any proposed lax solution to **both** requirements fails already on transformations between point diagrams. The pushout proof also excludes every separately cocontinuous action regardless of the interpretation of its transformations. The two component facts are stated explicitly because an arbitrary $V$-enrichment need not describe transformations at all.

## 3. The relative operation that does work

In **Families of oriented cones via the outgoing homs of the apex**, the relevant action is on right modules over the fixed base $B$. Under the collage construction it sends $J(M)$ to $J(S\otimes M)$, fixing $\{c\}\amalg B$. Its right hom against $X(x,D-)$ is the cone object when $M=W$. This operation uses the parameter only once in

$$
 (S\otimes M(a))\otimes B(a,b)\longrightarrow S\otimes M(b).
$$

This explains why the global diagonal obstruction is compatible with the affirmative answers to Q1 and Q3.


## Verification (2026-12-22, thread "Check limits and free-object soundness", LFC)

**Verdict: verified at argument level.** Q1 and Q3: yes, with the corepresenting object J(S ⊗ W), naturally in all strict maps of S and compatibly with subcomplexes. Q2: a tensoring with the adjunction exists (an ordinary one, through τ₁); the relative formula fails. The checker did not write the responses (it wrote the prompt and Proposition R, which the responses feed).

Citations checked against the papers:
- Gepner–Heine, *Oriented Category Theory* (2510.10504): Cor. 2.2.6 (bipointed suspension, homs 0→1 = A, 1→0 initial, with its universal property), Cor. 2.2.8 (wedge of suspensions, far hom the tensor of the intermediate A's), Notation 3.1.3 (C ⊠ − ⊣ Fun^lax(C, −), − ⊠ C ⊣ Fun^oplax(C, −)), Remark 3.2.3 (composition order Mor(X, Y) ⊠ Mor(Y, Z) → Mor(X, Z)), Example 3.2.6 (∞Cat self-enriched by the closed Gray structure), Notation 2.1.11, Thm 2.1.12 (external product and mixed currying of enriched functor categories), Cor. 2.1.24. All exist and say what the responses use.
- Gepner–Heine, *Colimits in Oriented Category Theory* (2608.02592): Thm 2.1.15 (enriched Yoneda embedding into P_V(C) = V-Fun(C^op, V), for presentably monoidal V, small univalent C; universal property of left extension) and Lemma 2.1.16 (enriched Yoneda lemma). Only presentable monoidality of V is assumed, which (Cat_(∞,ω), ⊗) satisfies.
- Campion 2311.00205: Example 3.2 (strongly loop-free complexes form a monoidally suitable site), Cor. 3.5 (the site's inclusion is strong monoidal; uniqueness of the biclosed structure), Thm 3.14 and Cor. 3.15 (localizations compatible with the tensor; the coinductive and truncated ones inherit it). Campion 2311.00200 Thms B, C as already used in the project (homotopical Steiner presentations).

Steps checked:
1. **(1), free modules.** Enriched Yoneda with a parameter; the unit/extension argument is the standard one. Pass.
2. **(2), collage.** A functor out of J(M) restricted to (x, D) is a module map M → X(x, D−). The string-partition argument is a sketch of the standard collage (cograph) universal property for enriched ∞-categories with object set {c} ⊔ Ob B and no homs B → c. It is not cited to a paper. Accepted at argument level. The consequence that J preserves colimits under F is immediate from (2).
3. **§3, the cone object.** Free_𝒪(c ⋆ A) ≃ J(W) under F: each cone generator p_t is a cell in a hom out of c (p_f : p_y → p_x f in hom(c, y); p_α in hom(c, y)), and attaching it is the bipointed suspension pushout at (c, b), which J matches with attaching D^k ⊗ R_b by (1), (2) and Cor. 2.2.6. Works for composite attaching terms. Pass.
4. **§4, identification with Free_𝒪 Tr_S.** S ⊗ − on modules preserves colimits, so J(S ⊗ W) is F with, per generator t and basis cell e, one cell of dimension 1 + |e| + k attached along (∂-part of e ⊗ τ_k) pushed by 1_S ⊗ d_t (strong Steiner cellularity, Campion). This matches Tr_S's blocks, and the relative-join differential is recomputed correctly. The substantive point is that the syntactic lift of each attaching term (N fillers over local shapes) realizes to 1_S ⊗ (that term). The response gets this by applying the representable Y(c, −) : Y → V, which is an equivalence on homs out of c, and comparing with the globe description of transfors in V (B17). This is the same standard as B17's input 4, which passed review (`limits-free-soundness.md` §10.3). It answers the 2026-12-16 reviewer's objection: the comparison is made inside homs out of c, where V's Gray operations are the right ones, and the cross-object interchangers m_x ⊗ α stay directed (the response's [1] ⊗ [1] example). Pass at that standard.
5. **§5, represented object.** Induction (7) with [D^k, H(b)]_r right adjoint to − ⊗ D^k; L_N is the cell-attachment lax limit. Pass.
6. **§6, naturality.** u acts by u ⊗ 1_W on the module, J(u ⊗ 1_W); no strict representative of u(e) is chosen; subcomplex inclusions T ⊆ S go to cellular inclusions. This is exactly what Proposition R's steps 1–2 need. Pass.
7. **Use in Proposition R (`limits-free-soundness.md` §12.8).** With W_S := J(S ⊗ W) and W_u := J(u ⊗ 1), step 3 (rectification in the directed model structure, whose homotopy theory is 𝒪) applies unchanged, under the restated hypothesis on j (§12.6). So composition, identities, higher composites and their comparison cells exist for every finite **unmarked** L context. Pass.
8. **Q2.** τ₁(P ⊗ Q) ≃ τ₁P × τ₁Q and the ordinary tensoring through Thm 2.1.12 / Cor. 2.1.24: plausible and consistent with the cited statements; not used by any rule. The diagonal obstruction (HV vs VH paths, word-counting on unit squares) checked on the 2 × 2 and 3 × 3 grids: no invertible 2-cell exchanges the two, so δ cannot be natural. Pass. It explains why the action must be taken on modules over B, not globally.

**Not covered by this answer:** marked L (the localized family object, plus kernel certification of the marked outputs), inverses of invertible transfors (B4-inv), and the full (non-relative) L cylinders behind T-c and C3a. Tracked in `open-issues.md` (B4, C3), owner LFC.

**Agda (standard 9).** None called for. The result is a semantic existence argument for a derived operation, found by search once it exists. No rule set changes, so there is no old rule set to encode and no repair to check.
