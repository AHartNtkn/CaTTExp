# Families of oriented cones via the outgoing homs of the apex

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
