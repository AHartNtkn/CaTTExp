# When is a lax construction indistinguishable from its strict counterpart? Locality for Gray-to-cartesian and lax-to-strict comparisons

*A self-contained problem. §2 lists what is known; those results are not re-asked. One earlier answer is cited at a permanent link as [GC]: <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/gray-cartesian-local-targets-2026-11-21.md> (problem statement, then Researcher Response 1).*

## 1. Setting

- **Cat_ω** is the ∞-category of (∞, ω)-categories, in Campion's inductive model or his coinductively complete model (arXiv 2311.00205, Examples 1.29, 1.34). If an answer depends on the model, say so. Cat_k ⊂ Cat_ω is the full subcategory of (∞, k)-categories (all cells above dimension k invertible), with reflector τ_k. S = Cat_0 is the ∞-category of spaces.
- **⊗** is Campion's Gray tensor on Cat_ω. It is closed on both sides and its unit is the terminal object pt. **×** is the cartesian product. **κ_{A,W} : A ⊗ W → A × W** is the canonical comparison, built from A ⊗ W → A ⊗ pt ≃ A and A ⊗ W → pt ⊗ W ≃ W.
- For a map c : X → Y, an object B is **c-local** if c* : Map(Y, B) → Map(X, B) is an equivalence.
- **Marked lax limits.** For a finite computad J, a diagram D : J → Cat_ω (in the lax sense: a lax functor out of the free ω-category on J, or equivalently a strict functor out of its lax resolution) and a set M of positive-dimensional generators of J, lim^M D is the lax limit in which the cone cells at generators in M are required invertible. For M ⊆ M′ there is a comparison lim^{M′} D → lim^M D. Lax cotensors C^W are the case of a constant diagram.

## 2. What is known

1. ([GC]) B is κ_{A,W}-local for all A, W exactly when B ∈ Cat_1. This uses that τ₁ is strong monoidal for ⊗ and preserves finite products (Campion Thm 3.14, Cor. 3.15; Goldthorpe arXiv 2307.00442, Lemma 3.0.3), and that τ_k(A ⊗ W) ≃ τ_kA ⊗_k τ_kW for every k.
2. κ_{A,W} is an equivalence whenever A ∈ S or W ∈ S. Proof: S ⊂ Cat_ω is left adjoint to the core, so A ≃ colim_A pt in Cat_ω. Both – ⊗ W and – × W preserve colimits, and κ_{pt,W} is the unitor. So κ_{A,W} ≃ colim_A κ_{pt,W}. The case W ∈ S is the mirror case.
3. κ_{D¹,D¹} is not an equivalence: its source is the lax square, and τ₂ of it is still the lax square.
4. Comparisons between colimits with different markings are τ_{k−1}-equivalences whenever k is at most the least dimension of the newly marked generators, because τ_{k−1} is a left adjoint and the reflected cocone cells are invertible.
5. Comparisons between limits of different laxness are not τ₀-equivalences in general. For the cospan pt →⁰ D¹ ←¹ pt, with D¹ = {0 → 1}, the lax limit is pt and the pseudo and strict limits are ∅. Bool is not local for ∅ → pt.

## 3. Questions

**Q1 (main).** Determine exactly the class of triples (A, W, B) in Cat_ω for which B is κ_{A,W}-local. In particular:
- (a) For a fixed A, is "κ_{A,W} is an equivalence for every W" equivalent to A ∈ S?
- (b) For fixed A and W, is the class of κ_{A,W}-local objects the full subcategory of objects local for τ_j(κ_{A,W}) for some j, depending on the dimensions in which A and W fail to be groupoids? For example, is every B ∈ Cat_k local for κ_{A,W} when A ∈ Cat_j and W ∈ Cat_l with some explicit relation between j, l and k?
- (c) Is there a natural uniform statement, for example in terms of the dimension of the cells that κ_{A,W} collapses, that contains 1, 2 and 3 as special cases?

**Q2 (main).** For every finite computad J, every pair of markings M ⊆ M′ and every k ≥ 0, characterize when τ_k(lim^{M′} D → lim^M D) is an equivalence for every diagram D. Equivalently, give the largest class of targets B that are local for all of these comparisons at a given (J, M, M′). For which (J, M, M′) does it contain the discrete objects? The same question for lax cotensors C^{W, M′} → C^{W, M}.

**Q3 (main).** Products are the only finite limits that have a lax counterpart with a left-adjoint universal property, namely the Gray tensor, which comes with a comparison to the limit that τ₁ inverts. Is there such a counterpart for other finite limit shapes? That is, for a finite computad J, a construction G_J(D), defined as a colimit of Gray tensors of the D_v, with a natural comparison G_J(D) → lim D inverted by τ_k for some k. For pullbacks, does τ₁ preserve pullbacks? If not, give a counterexample and the largest class of pullbacks it preserves.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1(a), and Q1(b) for A, W ∈ Cat_1.

## 4. What counts as a solution

Proofs at the level of [GC], with precise citations for facts about Campion's Gray tensor and the truncation functors, or explicit counterexamples.

## 5. Literature

Searched 2026-12-14. Campion, *The Gray tensor product of (∞, n)-categories*, arXiv 2311.00205. Goldthorpe, arXiv 2307.00442. Loubaton, *Categorical theory of (∞, ω)-categories*, arXiv 2406.05425 (lax (co)limits, Gray tensor). Gepner–Heine, arXiv 2510.10504 (oriented ∞-categories). Ara–Maltsiniotis, arXiv 1607.00668 (strict Gray tensor, lax comma objects). None of these states the locality classes asked for.

# Researcher Response 1

## Gray-to-cartesian locality and marked limits

### Complete resolution of Q1–Q4

14 December 2026.

The questions have the following answers. All assertions apply to both completeness models specified in the problem.

| Question | Exact answer | Proof |
|---|---|---|
| Q1: arbitrary triples | Explicit additional complicial markings give necessary and sufficient invertibility tests. | Theorem 1.1 |
| Q1(a): universal factor | A factor is a space if and only if comparison with the single interval is an equivalence. | Theorem 1.2 |
| Q1(b–c): dimension bounds | First noninvertible dimensions \(p,q\) give the sharp guaranteed target level \(p+q-1\). Finite upper bounds \(j,\ell\) give the optimal uniform cutoff \(j+\ell\). A fixed unbounded pair can have no finite cutoff. | Theorems 1.3, 1.4, 1.6 |
| Q1 and Q4: two \((\infty,1)\)-category factors | Test the interchange 2-cells against the right 2-core of the target. Composition relations affect the answer. | Theorem 1.5 |
| Q2: arbitrary marked limits | Two canonical weight diagrams determine every universal \(\tau_k\) test and the full class of local targets. Discrete targets are universally local exactly when all spaces are. | Theorems 2.1–2.3 |
| Q2: marked cotensors | Two explicit cartesian functor-category maps give the corresponding classification. | Corollary 2.4 |
| Q3: finite limit shapes | A fixed construction from colimits and Gray tensors exists exactly when the terminal weight retracts from the finite coproduct of covariant representables. When it exists, \(\tau_1\) suffices. | Theorem 3.1 |
| Q3: pullbacks | No such fixed construction exists, already for discrete cospans. The functor \(\tau_1\) preserves every pullback over \(C\) exactly when \(C\in\mathrm{Cat}_1\). | Corollary 3.2, Proposition 3.3, Theorem 3.4 |
| Q3: individual pullbacks | Matching equivalences and groupoid completions of specified hom-category pullbacks give necessary and sufficient conditions. | Theorem 3.5 |

#### Conventions and established inputs

All products, pullbacks, colimits, and mapping spaces are derived in the indicated infinity-category. An invertible cell means an equivalence in its corresponding hom category. Groupoid completion \(\tau_0\), the maximal subgroupoid \(c_0\), and the set of connected components \(\pi_0\tau_0\) remain distinct throughout.

For marked limits, the constant-diagram case is the cartesian internal functor category, as in Loubaton's marked-limit definition. Section 2 constructs the cone weights on the actual chosen lax resolution. Sections 2 and 3 use that same enriched source. The ordinary arrow and cospan calculations use normal diagrams; the general criteria use the resolved weights without changing conventions.

For Q3, “a colimit of Gray tensors of the vertex values” means a fixed formula whose indexing categories do not depend on first computing the desired limit. Section 3.1 specifies the allowed operations. Without this qualification, indexing by the desired answer would make the proposed restriction vacuous.

The established tensor inputs are that \(\tau_k\) is strong monoidal for the appropriate Gray tensors and that \(\tau_1\) sends the Gray-to-cartesian comparison to an equivalence. See [Campion, Theorem 3.14 and Corollary 3.15](https://arxiv.org/html/2311.00205v1). The finite reflectors preserve products; the enrichment construction of the adjunctions is given in [Goldthorpe, Lemma 3.0.3](https://arxiv.org/pdf/2307.00442). These facts are used as inputs. The classifications and counterexamples are proved below.

### 1. Gray-to-cartesian locality: Q1 and Q4

Write \(\mathcal C\) for either the inductively complete or the coinductively complete theory in the question. All mapping spaces below are derived mapping spaces. For finite \(r\), use the adjunctions

\[
\tau_r:\mathcal C\rightleftarrows\mathrm{Cat}_r:\iota_r,
\qquad
\iota_r:\mathrm{Cat}_r\rightleftarrows\mathcal C:c_r.
\]

Thus \(\tau_r\) inverts cells above dimension \(r\), whereas \(c_r\) retains all cells through dimension \(r\) and only invertible cells in higher dimensions. In particular, \(\tau_0\) is groupoid completion and \(c_0\) is the maximal subgroupoid. These are different functors.

For a map \(f:X\to Y\), let

\[
\operatorname{Loc}(f)=
\{B:\operatorname{Map}(Y,B)\longrightarrow\operatorname{Map}(X,B)
\text{ is an equivalence}\}.
\]

#### 1.1. An exact criterion for arbitrary triples

**Theorem 1.1.** Choose fibrant saturated complicial models \(X,Y,Z\) for \(A,W,B\), respectively. In the coinductive theory, choose these models for the images under the inclusion into the inductive theory. Let \(tX_n\) denote the marked \(n\)-simplices, and set \(tX_0=tY_0=\varnothing\).

For \(n\geq1\), define

\[
\begin{aligned}
T^{\mathrm G}_n(X,Y)
&=\left\{(x,y)\in X_n\times Y_n:
\text{for every }0\leq p\leq n,\quad
x|_{[0,p]}\in tX_p\ \text{or}\ y|_{[p,n]}\in tY_{n-p}
\right\},\\
T^{\times}_n(X,Y)&=tX_n\times tY_n,\\
E_n(X,Y)&=T^{\times}_n(X,Y)\setminus T^{\mathrm G}_n(X,Y).
\end{aligned}
\]

Then \(B\in\operatorname{Loc}(\kappa_{A,W})\) if and only if

\[
\boxed{\quad
\text{for every marked simplicial map }F:X\otimes Y\longrightarrow Z,
\quad F(\sigma)\in tZ_n
\text{ for every }n\geq2\text{ and }\sigma\in E_n(X,Y).
\quad}
\tag{1.1}
\]

Equivalently, the simplices to test are precisely those pairs \((x,y)\) such that both \(x,y\) are marked, but for some decomposition \(n=p+q\) with \(p,q>0\), both

\[
x|_{[0,p]}\notin tX_p,
\qquad
y|_{[p,n]}\notin tY_q.
\tag{1.2}
\]

This criterion specifies the simplices and their boundaries directly from the two inputs. It does not impose a global truncation condition on \(B\).

**Proof.** The complicial Gray tensor has underlying simplicial set \(X\times Y\), with the marking rule \(T^{\mathrm G}\) above. This is [Ozornova–Rovelli–Verity, Definition 1.15](https://arxiv.org/pdf/2007.01235). The two extreme decompositions \(n=0+n=n+0\) show that \(T^{\mathrm G}_n\subseteq T^{\times}_n\). Their difference is exactly (1.2). A degenerate simplex of the product is already Gray-marked.

The tensor represents the derived Gray tensor by [Ozornova–Rovelli–Verity, Corollary 2.3](https://arxiv.org/pdf/2007.01235). The identification with the tensor in the question uses the equivalence between saturated complicial sets and complete \(\Theta\)-models, together with agreement on strict Gray cubes and uniqueness of the extension. The model equivalence is [Loubaton, Theorem 3.3.1.7](https://arxiv.org/pdf/2207.08504); the tensor identification is explicitly recorded in [Masuda, Remark 2.4.10, footnote 3](https://nmasuda2.github.io/notes/thesis_stable.pdf), using [Campion, Corollary 4.6 and Theorem 4.12](https://arxiv.org/html/2311.00205v1).

The marked simplicial product of \(X,Y\) represents the categorical product. Indeed, the diagonal functor from the complicial model category to its product model category preserves cofibrations and trivial cofibrations. Its right adjoint, the binary product, is therefore right Quillen, so the product of fibrant models computes the derived product.

Consequently \(\kappa_{A,W}\) is represented by the identity on the underlying simplicial set, adjoining exactly the markings \(E_n(X,Y)\). More explicitly, it is the pushout of

\[
\coprod_{n\geq2}\coprod_{\sigma\in E_n(X,Y)}\Delta[n]
\longrightarrow
\coprod_{n\geq2}\coprod_{\sigma\in E_n(X,Y)}\Delta[n]^t,
\tag{1.3}
\]

along the maps classifying the indicated simplices. Here \(\Delta[n]^t\) is obtained from the minimally marked simplex by marking its top simplex. The maps in (1.3) are cofibrations, and all complicial sets are cofibrant, so this pushout computes the corresponding derived pushout.

Mapping a marking adjunction into a saturated fibrant model asks that the specified cell be invertible. Its extension space is contractible when that condition holds and empty otherwise: an equivalence has a contractible space of coherent inverse data. Thus restriction along \(\kappa_{A,W}\) identifies \(\operatorname{Map}(A\times W,B)\) with the union of the path components of \(\operatorname{Map}(A\otimes W,B)\) satisfying (1.1). In particular, it is a monomorphism of spaces; this also follows independently from [Gepner–Heine, Theorem 4.1.10](https://arxiv.org/pdf/2510.10504).

Ordinary maps from a cofibrant model into a fibrant model represent all derived homotopy classes. The condition that a specified cell be invertible is invariant under equivalence of functors. Therefore testing every such \(F\) is equivalent to asking that this union of path components be the entire mapping space. This proves (1.1).

For the coinductive theory, let \(L\) denote the reflector from the inductive theory. Its inclusion preserves products, and its tensor is \(L(A\otimes W)\); these monoidal localizations are covered by [Campion, Theorem 3.14 and Corollary 3.15](https://arxiv.org/html/2311.00205v1). For coinductively complete \(B\), adjunction gives

\[
\operatorname{Map}(L(A\otimes W),B)
\simeq\operatorname{Map}(A\otimes W,B).
\]

The product \(A\times W\) is already coinductively complete. Hence the same mapping-space comparison and the same marking criterion compute locality in that theory. \(\square\)

#### 1.2. A single interval test detects spaces

**Theorem 1.2.** Let \(I=[1]\). For any \(A\), the following conditions are equivalent:

1. \(A\) is a space.
2. \(\kappa_{A,I}\) is an equivalence.
3. \(\kappa_{I,A}\) is an equivalence.
4. \(\kappa_{A,W}\) is an equivalence for every \(W\).
5. \(\kappa_{W,A}\) is an equivalence for every \(W\).

Thus the converse proposed in Q1(a) is true, including for \(A=\varnothing\).

**Proof.** If \(A\) is a space, every positive-dimensional simplex of a saturated model of \(A\) is marked. The sets \(E_n\) in Theorem 1.1 are then empty, in either tensor order. This proves the implications from condition 1.

For the converse, first suppose that \(\kappa_{I,A}\) is an equivalence. Write \(\partial I=\{0,1\}\). In the category of bipointed higher categories, form

\[
P_{\mathrm G}(A)
=(I\otimes A)\coprod_{A\amalg A}\partial I,
\qquad
P_{\times}(A)
=(I\times A)\coprod_{A\amalg A}\partial I.
\tag{1.4}
\]

The suspension quotient formula gives

\[
P_{\mathrm G}(A)\simeq\Sigma A,
\]

where \(\Sigma A\) has two selected vertices, hom \(A\) from the first to the second, terminal identity homs, and empty hom in the reverse direction. This is [Campion, Lemma 3.8](https://arxiv.org/html/2311.00205v1).

We next compute the cartesian quotient. If \(C\) has selected vertices \(x,y\), let

\[
R_C(x,y)=\{(x,y)\}\times_{C\times C}\operatorname{Fun}_{\times}(I,C).
\]

Cartesian arrow evaluation is conservative in every dimension, so this fiber is a space and is precisely

\[
R_C(x,y)\simeq c_0\operatorname{Hom}_C(x,y).
\]

The conservative evaluation and space-fiber description are stated in [Gepner–Heine, §1.3](https://arxiv.org/pdf/2510.10504). The universal property of the pushout in (1.4) now gives

\[
\begin{aligned}
\operatorname{Map}_{\partial I/}(P_{\times}(A),C)
&\simeq\operatorname{Map}(A,R_C(x,y))\\
&\simeq\operatorname{Map}(\tau_0A,c_0\operatorname{Hom}_C(x,y))\\
&\simeq\operatorname{Map}_{\partial I/}(\Sigma\tau_0A,C).
\end{aligned}
\]

Bipointed Yoneda therefore identifies \(P_{\times}(A)\) with \(\Sigma\tau_0A\), and the map induced by \(\kappa_{I,A}\) with the suspension of \(A\to\tau_0A\). The assumed equivalence gives an endpoint-preserving equivalence

\[
\Sigma A\longrightarrow\Sigma\tau_0A.
\]

Its map on the hom between the two selected vertices is \(A\to\tau_0A\), so this map is an equivalence. Hence \(A\) is a space. This uses the fully faithful **bipointed** suspension, not an assertion that unpointed suspension is fully faithful.

Finally, an opposite involution reverses the Gray tensor order and preserves the cartesian comparison; see [Gepner–Heine, Proposition 3.1.7](https://arxiv.org/pdf/2510.10504). Since \(I^{\mathrm{op}}\cong I\), an equivalence \(\kappa_{A,I}\) implies the already treated interval test for the corresponding opposite of \(A\). A category is a space exactly when its opposite is. The remaining implications follow by taking \(W=I\). \(\square\)

#### 1.3. Sharp bounds from the first noninvertible dimensions

Let \(p(A)\) be the least positive dimension of a noninvertible cell of \(A\), and put \(p(A)=\infty\) when \(A\) is a space. The assertion \(p(A)\geq p\) means that every positive-dimensional cell below dimension \(p\) is invertible; it does not impose an upper bound on dimension.

**Theorem 1.3.** Suppose \(p(A)\geq p\) and \(p(W)\geq q\), with finite \(p,q\geq1\). Then

\[
\tau_{p+q-1}(\kappa_{A,W})\text{ is an equivalence},
\qquad
\mathrm{Cat}_{p+q-1}\subseteq\operatorname{Loc}(\kappa_{A,W}).
\tag{1.5}
\]

This bound is optimal for every pair \((p,q)\): there are inputs whose first noninvertible dimensions are exactly \(p,q\) and a target in \(\mathrm{Cat}_{p+q}\) which is not local. If either input is a space, every target is local.

**Proof of the bound.** In saturated models, all positive-dimensional simplices below dimensions \(p,q\), respectively, are marked. A failed split in (1.2) must therefore have its first dimension at least \(p\) and its second dimension at least \(q\). Consequently

\[
E_n(X,Y)=\varnothing\qquad(n<p+q).
\]

A target in \(\mathrm{Cat}_{p+q-1}\) has every cell of dimension at least \(p+q\) invertible. Theorem 1.1 therefore makes every such target local. By the adjunction defining \(\tau_{p+q-1}\) and Yoneda in \(\mathrm{Cat}_{p+q-1}\), this is equivalent to the first assertion of (1.5). The assertion for spaces is Theorem 1.2. \(\square\)

**Explicit sharpness construction.** For \(d\geq1\), let

\[
C_d=B^d(\mathbb N,+)
\]

be the strict \(d\)-category with one cell in each dimension below \(d\), with \(d\)-cells the nonnegative integers, with all their compositions given by addition, and with only identity cells in dimensions above \(d\). Its invertible \(d\)-cells consist only of \(0\), so its first noninvertible dimension is exactly \(d\).

Here is a direct complicial map realizing the required Gray bimorphism. It also verifies the coherence without assuming an identification of arbitrary derived and underived strict Gray tensors. The Street nerve \(X_d\) of \(C_d\) has the following concrete description:

\[
(X_d)_n
=\{a\in C^d(\Delta[n];\mathbb Z):\delta a=0,
\ a[i_0,\ldots,i_d]\geq0\}.
\tag{1.6}
\]

Cochains are normalized, so their values on repeated vertices are zero. A positive-dimensional \(n\)-simplex is marked when \(n\ne d\), or when \(n=d\) and its top coefficient is zero. To obtain (1.6), apply the adjunction between strict higher categories and augmented directed complexes to the complex with \(\mathbb Z\) in degrees \(0,d\), zero differential, augmentation the identity in degree zero, and positive monoids \(\mathbb N\). The normalized chains of \(\Delta[n]\) present its oriental. A positive chain map is exactly a cocycle as in (1.6). These inputs are [Steiner, Theorem 2.11, Example 3.8, and Theorem 5.6](https://arxiv.org/pdf/math/0403237).

Put \(d=p+q\). Define

\[
F:X_p\otimes X_q\longrightarrow X_d,
\qquad F(a,b)=a\smile b,
\]

using the explicit formula

\[
(a\smile b)[i_0,\ldots,i_d]
=a[i_0,\ldots,i_p]\,b[i_p,\ldots,i_d].
\tag{1.7}
\]

The identity

\[
\delta(a\smile b)
=(\delta a)\smile b+(-1)^p a\smile(\delta b)
\]

shows that the result is a cocycle. All its values are nonnegative. Formula (1.7) is natural under order-preserving maps, including degeneracies: a repeated vertex forces a repeated vertex in at least one of its two factors. Thus it defines a simplicial map.

It also preserves the Gray markings. Only dimension \(d\) needs checking, because every other positive dimension is marked in \(X_d\). For a Gray-marked \(d\)-simplex, the split \(d=p+q\) says that its front \(p\)-simplex or its back \(q\)-simplex is marked. The corresponding coefficient in (1.7) is zero, so its image is marked. This proves that \(F\) is a map of marked simplicial sets and therefore induces a functor

\[
C_p\otimes C_q\longrightarrow C_{p+q}.
\]

On the pure positive-dimensional cells this functor is the identity cell \(0\), while on a mixed cell indexed by \((a,b)\) it is \(ab\). The usual bimorphism relations are the two distributive identities for multiplication over addition; (1.7) verifies all their simplicial coherences.

To see that this functor fails to factor through the cartesian comparison, take the \(p\)-simplex of \(X_p\) with top coefficient \(1\), and pull it back along

\[
\alpha:[d]\to[p],\qquad\alpha(i)=\min(i,p).
\]

Likewise pull back the coefficient-\(1\) \(q\)-simplex along

\[
\beta:[d]\to[q],\qquad\beta(i)=\max(i-p,0).
\]

Call the resulting \(d\)-simplices \(x,y\). Both are marked because \(d>p,q\). Their front \(p\)- and back \(q\)-coefficients equal \(1\), so \((x,y)\in E_d(X_p,X_q)\). But

\[
F(x,y)[0,\ldots,d]=1.
\]

Its image is a noninvertible \(d\)-cell. Theorem 1.1 proves

\[
C_{p+q}\notin\operatorname{Loc}(\kappa_{C_p,C_q}),
\]

as required. The nerves used here are saturated: the displayed strict categories have no nonidentity equivalences, and the markings are precisely their identity cells. The same counterexample applies in both completeness theories by the last paragraph of Theorem 1.1. \(\square\)

#### 1.4. Finite upper bounds and the correct target core

**Theorem 1.4.** If \(A\in\mathrm{Cat}_j\) and \(W\in\mathrm{Cat}_\ell\), for finite \(j,\ell\), then

\[
A\otimes W\in\mathrm{Cat}_{j+\ell},
\qquad
A\times W\in\mathrm{Cat}_{\max(j,\ell)}.
\tag{1.8}
\]

Consequently

\[
\operatorname{Loc}(\kappa_{A,W})
=\operatorname{Loc}(\tau_{j+\ell}\kappa_{A,W}).
\tag{1.9}
\]

For every target \(B\), locality depends only on \(c_{j+\ell}B\):

\[
B\in\operatorname{Loc}(\kappa_{A,W})
\quad\Longleftrightarrow\quad
c_{j+\ell}B\in\operatorname{Loc}(\kappa_{A,W}).
\tag{1.10}
\]

If \(j,\ell>0\), the cutoff \(j+\ell\) in (1.9) is optimal uniformly over inputs with those upper bounds. If only those upper bounds are specified, the largest universally guaranteed target level is \(\mathrm{Cat}_1\). If either upper bound is zero, every target is local.

**Proof.** The Gray dimension estimate in (1.8) is [Gepner–Heine, Remark 3.1.6](https://arxiv.org/pdf/2510.10504). It also follows by expressing each factor as a colimit of its finite-dimensional \(\Theta\)-shapes: tensor preserves these colimits separately, tensor dimensions of the shapes add, and the inclusion of \(\mathrm{Cat}_{j+\ell}\) preserves colimits because it has right adjoint \(c_{j+\ell}\). The product bound follows because products preserve the condition that cells above a specified dimension be invertible.

Both source and target of \(\kappa_{A,W}\) already belong to \(\mathrm{Cat}_{j+\ell}\). Hence \(\tau_{j+\ell}\) leaves the map unchanged, proving (1.9). The right adjunction gives

\[
\begin{aligned}
\operatorname{Map}(A\otimes W,B)
&\simeq\operatorname{Map}(A\otimes W,c_{j+\ell}B),\\
\operatorname{Map}(A\times W,B)
&\simeq\operatorname{Map}(A\times W,c_{j+\ell}B),
\end{aligned}
\]

which proves (1.10). In particular, replacing the target by \(\tau_{j+\ell}B\) would use the wrong adjunction.

For optimality take \(A=C_j\), \(W=C_\ell\), and \(B=C_{j+\ell}\) from Theorem 1.3. This target is not local for \(\kappa_{A,W}\). For every \(r<j+\ell\), however, \(c_rB\simeq\mathrm{pt}\). Thus \(B\) is local for every map between \(r\)-categories, in particular for \(\tau_r\kappa_{A,W}\). No smaller uniform cutoff works.

Finally \(p,q\geq1\) always gives locality of every \(\mathrm{Cat}_1\)-target by Theorem 1.3. When \(j,\ell\geq1\), both factors are allowed to equal \(I\); their mixed square can be sent to the noninvertible cell \(1\in C_2\), so a guarantee for all \(\mathrm{Cat}_2\)-targets is impossible. A zero upper bound makes the corresponding input a space, and Theorem 1.2 applies. \(\square\)

#### 1.5. The complete criterion when both factors are infinity-categories

**Theorem 1.5.** Suppose \(A,W\in\mathrm{Cat}_1\). For each pair of arrows \(a\) of \(A\) and \(w\) of \(W\), let \(\chi_{a,w}\) denote the corresponding Gray interchange \(2\)-cell. Then

\[
\boxed{\quad
B\in\operatorname{Loc}(\kappa_{A,W})
\quad\Longleftrightarrow\quad
\text{every }F:A\otimes W\to c_2B
\text{ sends every }\chi_{a,w}\text{ to an invertible }2\text{-cell}.
\quad}
\tag{1.11}
\]

**Proof.** The tensor belongs to \(\mathrm{Cat}_2\), so Theorem 1.4 reduces the target to \(c_2B\). In dimension two, the comparison is precisely the localization at these interchange cells. This is the case with middle factor terminal in [Abellán–Gagna–Haugseng, Corollary 2.8.3](https://link.springer.com/article/10.1007/s00029-025-01084-z); it also follows by specializing the marking adjunction in Theorem 1.1. A map out of a localization extends exactly when it sends its specified cells to equivalences, proving (1.11). \(\square\)

The following two computations show why (1.11) cannot be replaced by a condition depending only on the dimensions or on whether the two factors are groupoids.

Let \(E\) be the ordinary category with one vertex and arrows \(1,e\), subject to \(e^2=e\). Set \(B=C_2=B^2(\mathbb N,+)\). A functor \(E\otimes I\to B\) has unique choices on vertices and arrows. Its only potentially nonidentity interchange is an integer

\[
t=F(\chi_{e,u})\in\mathbb N,
\]

where \(u\) is the nonidentity arrow of \(I\). Compatibility with composition in \(E\) imposes

\[
t=F(\chi_{e^2,u})=t+t.
\]

Hence \(t=0\). All functor coherence equivalences are identities because \(B\) has no nonidentity invertible cells. The same observation makes the mapping spaces discrete. Therefore

\[
\operatorname{Map}(E\otimes I,B)\simeq\mathrm{pt}
\simeq\operatorname{Map}(E\times I,B),
\]

and \(B\) is \(\kappa_{E,I}\)-local.

For \(I\otimes I\), by contrast, the single interchange can be assigned any integer \(n\geq0\), with no idempotence relation. Thus

\[
\operatorname{Map}(I\otimes I,B)\simeq\mathbb N,
\qquad
\operatorname{Map}(I\times I,B)\simeq\mathrm{pt},
\]

and restriction is the inclusion \(\{0\}\hookrightarrow\mathbb N\). Both input pairs consist of non-groupoids in \(\mathrm{Cat}_1\), but they give different locality classes. The composition relation \(e^2=e\) is what distinguishes them.

For the particular pair \((I,I)\), the class has a simple intrinsic description:

\[
\operatorname{Loc}(\kappa_{I,I})
=\{B:\text{every }2\text{-cell of }B\text{ is invertible}\}
=\{B:c_2B\in\mathrm{Cat}_1\}.
\tag{1.12}
\]

Indeed, any \(2\)-cell \(\alpha:f\Rightarrow g\) labels a Gray square with two identity boundary arrows, so locality forces \(\alpha\) to be invertible. Conversely that condition makes every interchange image invertible. Formula (1.12) places no restriction on noninvertible cells in dimensions at least three.

#### 1.6. A fixed pair for which no finite cutoff exists

**Theorem 1.6.** Without finite upper bounds on the inputs, there need not be any finite \(r\) satisfying

\[
\operatorname{Loc}(\kappa_{A,W})
=\operatorname{Loc}(\tau_r\kappa_{A,W}).
\]

This can fail for one fixed pair with \(p(A)=p(W)=1\).

**Proof.** Take

\[
A=\coprod_{n\geq1}C_n,
\qquad W=C_1.
\]

Fix any finite \(r\geq0\), and set \(B=C_{r+2}\). Since \(c_rB\simeq\mathrm{pt}\), this \(B\) is local for every map between \(r\)-categories. In particular,

\[
B\in\operatorname{Loc}(\tau_r\kappa_{A,W}).
\]

Tensor preserves coproducts. On the summand \(C_{r+1}\otimes C_1\), use the cup-product functor from Theorem 1.3,

\[
C_{r+1}\otimes C_1\longrightarrow C_{r+2},
\]

and use the constant functor on every other summand. The resulting functor \(A\otimes W\to B\) sends a specified mixed \((r+2)\)-cell to \(1\in\mathbb N\), which is noninvertible. It cannot extend through \(A\times W\), by Theorem 1.1. Consequently

\[
B\notin\operatorname{Loc}(\kappa_{A,W}).
\]

This proves the inequality of locality classes for every finite \(r\). The summand \(C_1\) of \(A\), and \(W=C_1\), give \(p(A)=p(W)=1\). Thus the first noninvertible dimensions determine the sharp guaranteed target level in Theorem 1.3, but cannot determine a finite truncation cutoff for the full locality class. \(\square\)

### 2. Marked limits: two diagrams determine the answer

There is an exact classification for every finite computad and every change of marking. It uses two diagrams constructed from the shape and its markings. It also determines the complete class of local targets, rather than only its intersection with the subcategories \(\mathrm{Cat}_k\).

#### 2.1. Convention and explicit cone weights

Here a marked lax limit has the standard enriched universal property. In particular, its constant-diagram case uses the **cartesian** internal functor category. Loubaton gives

\[
\operatorname{lim}^{\varnothing}_{W}\operatorname{const}C
 \simeq \operatorname{Fun}_{\times}(W,C),
\qquad
\operatorname{lim}^{\mathrm{all}}_{W}\operatorname{const}C
 \simeq \operatorname{Fun}_{\times}(\tau_0W,C)
\]

in Example 4.2.3.13; Definition 4.2.3.3 specifies the marked universal property. A Gray internal hom is a different functor. [Loubaton, §4.2.3](https://arxiv.org/pdf/2406.05425)

Put \(\mathcal C=\mathrm{Cat}_\omega\). Fix the common strict source \(K\) used to interpret the diagrams: take \(K=J\) for strict diagrams, or use the chosen lax resolution for lax diagrams. Let \(\mathcal E\) be the category of \(K\)-diagrams, enriched over \((\mathcal C,\times)\). Write

\[
\mathcal E(X,Y)\in\mathcal C
\]

for its internal category of strong coherent natural transformations. This is an internal higher category, not the mapping space \(\operatorname{Map}_{\mathcal E}(X,Y)\).

The weight \(P_M:K\to\mathcal C\) is constructed as follows. Adjoin a cone vertex \(*\), a leg \(\lambda_v:*\to v\) for each vertex, and the conical \((d+1)\)-cell \(\lambda_g\) for every \(d\)-generator \(g\), with the prescribed composition and resolution coherences. Invert \(\lambda_g\) for \(g\in M\), and call the resulting cone category \(K_M^{\lhd}\). Define

\[
P_M(v)=\operatorname{hom}_{K_M^{\lhd}}(*,v).
\tag{2.1}
\]

Postcomposition by cells of \(K\) defines the diagram structure. The old vertices retain their original hom categories: every new cell has initial vertex \(*\), no arrow leads from an old vertex to \(*\), and the cells being inverted have dimension at least two.

The category \(K_M^{\lhd}\) is the collage of this weight. A map \(P_M\to D\) assigns exactly the marked cone data. Applying the same description with a parameter \(T\) gives

\[
\operatorname{Map}(T,\operatorname{lim}^{M}D)
 \simeq
\operatorname{Map}_{\mathcal E}
 \bigl(P_M\times\operatorname{const}T,D\bigr).
\]

Therefore

\[
\boxed{\operatorname{lim}^{M}D\simeq\mathcal E(P_M,D).}
\tag{2.2}
\]

This also verifies the higher cone maps: their invertibility requirements are imposed in the weight before taking the internal hom. Merely selecting cone vertices whose specified cells are invertible would not specify the enriched universal property.

For an ordinary category \(J\), the formula is especially explicit:

\[
P_\varnothing(v)=J/v,
\qquad
P_M(v)=(J/v)
 [\text{slice arrows projecting to }M\text{ inverted}].
\tag{2.3}
\]

The higher-computad version is fixed by (2.1), including the chosen lax resolution. The weights use only the shape and marking data.

For the remainder of this section, abbreviate

\[
P=P_M,\qquad Q=P_{M'},\qquad u:P\longrightarrow Q.
\]

The comparison in Q2 is

\[
c_D=\mathcal E(u,D):
\mathcal E(Q,D)\longrightarrow\mathcal E(P,D).
\tag{2.4}
\]

Construct the following two maps:

\[
\begin{aligned}
a&=c_P:
\mathcal E(Q,P)\longrightarrow\mathcal E(P,P),\\
b&=c_Q:
\mathcal E(Q,Q)\longrightarrow\mathcal E(P,Q).
\end{aligned}
\tag{2.5}
\]

#### 2.2. Universal truncation equivalences

**Theorem 2.1.** For every \(k\geq0\), the following conditions are equivalent:

1. \(\tau_kc_D\) is an equivalence for every diagram \(D\).
2. Both \(\tau_ka\) and \(\tau_kb\) are equivalences.
3. \(u:P\to Q\) is an equivalence in the enriched category with hom categories \(\tau_k\mathcal E(X,Y)\).

Thus the universal quantifier over diagrams is replaced by the two explicitly constructed diagrams \(P\) and \(Q\).

**Proof.** Finite-product preservation of \(\tau_k\) supplies composition in the reflected enrichment:

\[
\tau_k\mathcal E(Y,Z)\times\tau_k\mathcal E(X,Y)
\simeq
\tau_k\bigl(\mathcal E(Y,Z)\times\mathcal E(X,Y)\bigr)
\longrightarrow\tau_k\mathcal E(X,Z).
\]

Condition 1 implies condition 2 by taking \(D=P,Q\). Assume condition 2. Essential surjectivity of \(\tau_ka\) supplies an arrow \(r:Q\to P\) in the reflected enrichment and an equivalence

\[
ru\simeq\operatorname{id}_P.
\]

Composing with \(u\) gives

\[
(ur)u\simeq u\simeq\operatorname{id}_Q u.
\]

Full faithfulness of \(\tau_kb\) then gives

\[
ur\simeq\operatorname{id}_Q.
\]

This proves condition 3. Conversely, precomposition by \(r\) gives an inverse to precomposition by \(u\) on every reflected hom category, proving condition 1. No lift of \(r\) to a map before reflection is required. \(\square\)

For \(k=0\), there is a direct description of condition 3. There must be a map \(r:Q\to P\), a finite zigzag of 1-cells in \(\mathcal E(P,P)\) from \(ru\) to \(\operatorname{id}_P\), and a finite zigzag of 1-cells in \(\mathcal E(Q,Q)\) from \(ur\) to \(\operatorname{id}_Q\). Here an actual map \(r\) can be chosen because groupoid completion creates no new connected components of vertices. The arrows of the zigzags need not be invertible before groupoid completion.

#### 2.3. The complete class of local targets

Write \(B^X=\operatorname{Fun}_{\times}(X,B)\) for the cartesian internal hom.

**Theorem 2.2.** If \(J\) has a vertex, the largest class of targets local for every comparison (2.4) is exactly

\[
\boxed{
\begin{aligned}
\mathcal L_{J,M,M'}=\{B:\;&
B^{\mathcal E(P,P)}\longrightarrow
B^{\mathcal E(Q,P)}\text{ is an equivalence, and}\\[-1mm]
&B^{\mathcal E(P,Q)}\longrightarrow
B^{\mathcal E(Q,Q)}\text{ is an equivalence}\}.
\end{aligned}}
\tag{2.6}
\]

The displayed maps are precomposition by \(a,b\). If \(J\) is empty, all comparisons are identities and \(\mathcal L_{J,M,M'}=\mathcal C\).

**Proof.** First establish stability under products in the arrow category. Choose a vertex \(v\), a point \(p:\mathrm{pt}\to P(v)\) given by its cone leg, and put \(q=u_vp\). Constant transformations and evaluation give

\[
T\xrightarrow{\delta_P}\mathcal E(P,\operatorname{const}T)
 \xrightarrow{\epsilon_P}T,
\qquad
T\xrightarrow{\delta_Q}\mathcal E(Q,\operatorname{const}T)
 \xrightarrow{\epsilon_Q}T.
\]

They satisfy

\[
\epsilon_P\delta_P=\operatorname{id}_T,
\quad
\epsilon_Q\delta_Q=\operatorname{id}_T,
\quad
c_{\operatorname{const}T}\delta_Q=\delta_P,
\quad
\epsilon_Pc_{\operatorname{const}T}=\epsilon_Q.
\]

Hence \(\operatorname{id}_T\) is a retract of \(c_{\operatorname{const}T}\) in the arrow category. Since internal hom preserves products in its second variable,

\[
c_{D\times\operatorname{const}T}
 =c_D\times c_{\operatorname{const}T}.
\]

It follows that \(c_D\times\operatorname{id}_T\) is an arrow retract of a member of the original comparison family. Consequently a target local for every \(c_D\) is local for

\[
a\times T\quad\text{and}\quad b\times T
\qquad\text{for every }T.
\tag{2.7}
\]

By cartesian closure, (2.7) is equivalent to the two internal-hom conditions in (2.6). This proves necessity.

For sufficiency, choose a small family \(\mathcal G\) generating \(\mathcal C\) under colimits, and localize at

\[
\{a\times G,b\times G:G\in\mathcal G\}.
\]

The resulting reflective localization \(R:\mathcal C\to\mathcal C_R\) exists because \(\mathcal C\) is presentable. This is the localization theorem of [Lurie, *Higher Topos Theory*, Proposition 5.5.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf).

Product with a fixed category preserves colimits, so the \(R\)-local targets are exactly those satisfying (2.7), hence exactly those in (2.6). They form an exponential ideal: if \(B\) is local, then for every \(S,T\),

\[
\operatorname{Map}(a\times T,B^S)
 \simeq\operatorname{Map}(a\times T\times S,B)
\]

is an equivalence, and the same holds for \(b\). Therefore \(R\)-equivalences are stable under products. Since local targets are also closed under products, the reflector preserves finite products:

\[
R(X\times Y)\simeq RX\times RY,
\qquad R(\mathrm{pt})\simeq\mathrm{pt}.
\]

Replace each enriched hom \(\mathcal E(X,Y)\) by \(R\mathcal E(X,Y)\). By construction, \(Ra\) and \(Rb\) are equivalences. The two-diagram argument of Theorem 2.1 makes \(u\) an equivalence in this reflected enrichment. Consequently \(Rc_D\) is an equivalence for every \(D\). Every \(R\)-local target is therefore local for every \(c_D\), proving sufficiency. \(\square\)

Formula (2.6) determines all local targets. Knowing only which \(\mathrm{Cat}_k\) lie in this class supplies less information; the arrow example below demonstrates the difference. Thus Q2's word “equivalently” should not identify these two amounts of information.

#### 2.4. Exactly when discrete targets are local

Let \(\pi_0X\) abbreviate \(\pi_0(\tau_0X)\): vertices modulo finite zigzags of 1-cells.

**Theorem 2.3.** The following conditions are equivalent:

1. Every discrete target belongs to \(\mathcal L_{J,M,M'}\).
2. \(\mathrm{Bool}\) belongs to \(\mathcal L_{J,M,M'}\).
3. Both \(\pi_0a\) and \(\pi_0b\) are bijections.
4. \(\tau_0c_D\) is an equivalence for every \(D\).
5. Every space belongs to \(\mathcal L_{J,M,M'}\).

**Proof.** Condition 1 implies condition 2. For a function of sets \(f:S\to T\), the restriction

\[
\mathrm{Bool}^{T}\longrightarrow\mathrm{Bool}^{S}
\]

is bijective exactly when \(f\) is bijective. Applying this fact to the two comparisons \(c_P,c_Q\) gives condition 3.

Apply \(\pi_0\tau_0\) to every enriched hom. Finite-product preservation gives an ordinary category. The two bijections of condition 3 make \(u\) an isomorphism in that category by the same two-diagram Yoneda argument. Therefore \(u\) is an equivalence in the category with mapping spaces \(\tau_0\mathcal E(X,Y)\): equivalences are detected as isomorphisms in its homotopy category. Theorem 2.1 gives condition 4. The reflector adjunction gives \(4\Longleftrightarrow5\), and condition 5 implies condition 1. \(\square\)

This equivalence between discrete and space-valued tests concerns the **entire comparison family**. For an individual map, a bijection on connected components does not imply equivalence of groupoid completions.

#### 2.5. Two complete calculations

##### One arrow, with the normal diagram convention

Let \(J=[1]\), so a normal diagram is a single functor, and mark its sole generator. Its two weights are

\[
P=(\mathrm{pt}\xrightarrow{0}[1]),
\qquad
Q=(\mathrm{pt}\longrightarrow\mathrm{pt}).
\]

A direct calculation gives

\[
\mathcal E(Q,P)\simeq\mathrm{pt},
\qquad
\mathcal E(P,P)\simeq[1],
\qquad
\mathcal E(Q,Q)\simeq\mathcal E(P,Q)\simeq\mathrm{pt}.
\]

The two endomorphisms of \(P\) are the constant-zero endomorphism and the identity, with the unique transformation from the former to the latter. Hence

\[
a:\mathrm{pt}\xrightarrow{0}[1],\qquad
b=\operatorname{id}_{\mathrm{pt}}.
\]

Theorem 2.2 gives

\[
\boxed{
\mathcal L_{[1],\varnothing,\{e\}}
=\{B:\text{every 1-cell of }B\text{ is an equivalence}\}.}
\tag{2.8}
\]

Indeed the condition is that source evaluation \(B^{[1]}\to B\) be an equivalence. It has a constant-arrow section. If all 1-cells of \(B\) are invertible, the canonical transformation from the constant source of an arrow to that arrow is pointwise an equivalence, giving the inverse equivalence. Conversely, equivalence of source evaluation makes every arrow equivalent to a constant arrow, which forces it to be invertible.

The class in (2.8) is larger than spaces. For a finite example, take the strict 2-category with one vertex, its identity 1-cell, and 2-endomorphisms \(\{0,1\}\), with both compositions given by maximum and identity \(0\). Its sole 1-cell is invertible, while its 2-cell \(1\) is not. Associativity, units, and interchange follow directly from the commutative idempotent monoid law.

The marking comparison is a universal \(\tau_0\)-equivalence. It is not a universal \(\tau_k\)-equivalence for any \(k\geq1\), because the test \(\mathrm{pt}\to[1]\) fails already among ordinary categories.

##### A pullback cospan

Let \(J=(0\to2\leftarrow1)\), and let \(M\subsetneq M'\). Choose a newly marked edge. Give its source the value \(\mathrm{pt}\) mapping to \(0\in[1]\); give the other source \(\mathrm{pt}\) mapping to \(1\in[1]\); set the central value to \([1]\).

The original marked cone category is terminal: its central vertex must be \(1\), its comparison along the new edge is \(0\to1\), and the other comparison is \(\operatorname{id}_1\). Every earlier marking is satisfied. The additional marking makes the cone category empty. The comparison is therefore

\[
\varnothing\longrightarrow\mathrm{pt}.
\]

By the product-retract argument in Theorem 2.2, every universally local target \(B\) must satisfy

\[
\operatorname{Map}(T,B)\simeq\mathrm{pt}
\qquad\text{for every }T.
\]

Yoneda forces \(B\simeq\mathrm{pt}\). Thus

\[
\boxed{
\mathcal L_{(0\to2\leftarrow1),M,M'}
=\{B:B\simeq\mathrm{pt}\}
\quad(M\subsetneq M').}
\tag{2.9}
\]

Every nontrivial change of marking for this shape fails the universal \(\tau_k\) condition for every \(k\geq0\). Equivalently, its weights give \(a:\varnothing\to\mathrm{pt}\) and \(b=\operatorname{id}_{\mathrm{pt}}\), up to equivalence.

Both examples mark a one-dimensional generator. Their different answers exclude any classification based only on dimensions of newly marked generators.

#### 2.6. Constant diagrams and marked cotensors

For the standard convention, put

\[
U=W[M^{-1}],\qquad V=W[(M')^{-1}],\qquad u:U\to V.
\]

Then the comparison is

\[
c_C:C^V\longrightarrow C^U.
\tag{2.10}
\]

If an explicit lax resolution is used, the convention-independent formula is

\[
U=\operatorname{colim}_K P,
\qquad
V=\operatorname{colim}_K Q.
\tag{2.11}
\]

The enriched colimit–constant-diagram adjunction gives (2.10) from (2.11). This avoids assuming an identification of two different resolutions.

Apply the preceding theorems to the cartesian enrichment of \(\mathcal C\) itself. The two tests are

\[
a:U^V\longrightarrow U^U,
\qquad
b:V^V\longrightarrow V^U.
\tag{2.12}
\]

**Corollary 2.4.** The following are exact classifications for marked cotensors:

* The comparison (2.10) is a \(\tau_k\)-equivalence for every \(C\) if and only if both maps in (2.12) become equivalences after \(\tau_k\).
* Its largest universal local-target class consists of the \(B\) for which

  \[
  B^{U^U}\longrightarrow B^{U^V},
  \qquad
  B^{V^U}\longrightarrow B^{V^V}
  \]

  are equivalences.
* This class includes the discrete targets if and only if both \(\pi_0a\) and \(\pi_0b\) are bijective. Equivalently, it includes all spaces.

For nonempty \(W\), any vertex supplies the evaluation required in Theorem 2.2. For empty \(W\), there is no change of marking and the comparison is an identity.

For example, if \(W=[1]\) and its edge is newly marked, then \(U=[1]\), \(V\simeq\mathrm{pt}\), and

\[
a:[1]\longrightarrow[2]
\]

includes the two constant functors in \(\operatorname{Fun}([1],[1])\). The other test is an identity. This again gives precisely the targets with invertible 1-cells. For necessity, let \(f:x\to y\) be arbitrary and compare the two vertices
\[
(x\xrightarrow{\operatorname{id}}x\xrightarrow f y),
\qquad
(x\xrightarrow f y\xrightarrow{\operatorname{id}}y)
\]
of the fiber of \(B^{[2]}\to B^{[1]}\) over \(f\). If restriction is an equivalence, they are equivalent in that fiber. The middle entry of this equivalence is an equivalence \(x\simeq y\), and naturality identifies it with \(f\). Thus \(f\) is invertible. Conversely, when every 1-cell is invertible, the constant-functor sections and pointwise-equivalence argument from (2.8) identify both \(B^{[1]}\) and \(B^{[2]}\) with \(B\), compatibly with restriction.

The constant and nonconstant cases are different. For the ordinary cospan, every localized shape \(W[M^{-1}]\) retains a terminal vertex. Evaluation there and the constant-functor section give a contraction of its functor category after groupoid completion. Thus every constant marking comparison for that shape is a universal \(\tau_0\)-equivalence, whereas every nontrivial marking comparison over arbitrary diagrams has the terminal-only class (2.9).

These classifications require equivalence tests on specified higher categories; they do not assert a terminating procedure for arbitrary presentations. They apply in either model once the chosen marked cone theory is interpreted by (2.2), using the ambient presentability, cartesian closure, and finite-product preservation of the reflectors.

### 3. Finite-limit constructions and preservation of pullbacks

#### 3.1. The precise class of permitted constructions

Write \(\mathcal C=\mathrm{Cat}_\omega\). Use the cartesian enrichment of \(\mathcal C\), and let \(K\) be the common enriched indexing category for the diagrams under consideration. For a lax diagram on the finite computad \(J\), use its specified lax resolution; this resolution can retain the finite vertex set of \(J\). Put
\[
\mathcal E=\operatorname{Fun}_{\mathcal C}(K,\mathcal C),
\qquad
\mathbf1(v)=\mathrm{pt}.
\]
The conical limit is the weighted limit
\[
\lim_KD=\mathcal E(\mathbf1,D).
\tag{3.1}
\]
In particular, the theorem below allows noninvertible higher cells in the indexing category. It does not replace \(K\) by its \((\infty,1)\)-reflection.

A **fixed formula using colimits and Gray tensors** is a functor of \(D\) generated by
\[
F::=\operatorname{ev}_v
\;\mid\;\underline C
\;\mid\;F_1\otimes\cdots\otimes F_r
\;\mid\;\operatorname*{colim}_{i\in I}F_i,
\tag{3.2}
\]
where \(r\) is finite, \(C\in\mathcal C\) is fixed, and the small indexing category \(I\) and the functors \(F_i\) are fixed independently of the values of \(D\). The maps in a colimit diagram may use the structure maps of \(D\). The zero-fold tensor is \(\mathrm{pt}\).

This qualification is necessary. If an indexing category may be chosen by first computing the answer, the proposed restriction does not specify a class of constructions: for example, a space \(X\) can be written as \(\operatorname*{colim}_{x\in X}\mathrm{pt}\).

#### 3.2. An exact theorem for all finite-vertex enriched shapes

For a vertex \(v\) of \(K\), write
\[
R_v=K(v,-)\in\mathcal E,
\qquad
R=\coprod_{v\in K_0}R_v.
\tag{3.3}
\]
Here \(K_0\) is the finite specified vertex set. A connected component of \(K\) means a connected component of the undirected graph whose edges are its 1-cells. Higher cells have parallel boundaries and therefore do not change this partition.

**Theorem 3.1 (classification of shapes).** The following conditions are equivalent.

1. There are a fixed formula \(G_K\) of the form (3.2), a natural comparison
   \[
   G_K(D)\longrightarrow\lim_KD,
   \]
   and an integer \(k\ge0\) such that its image under \(\tau_k\) is an equivalence for every \(D\in\mathcal E\).
2. The terminal weight \(\mathbf1\) is a retract of the explicit finite coproduct \(R\) in (3.3).
3. On each connected component \(K_\lambda\), the terminal weight is a retract of one covariant representable \(K_\lambda(j_\lambda,-)\).
4. Each connected component of the enriched idempotent completion of \(K\) has an initial vertex.

When these conditions hold, a construction exists with \(k=1\). Thus they also characterize existence with \(k=0\).

In condition 4, the enriched idempotent completion means the full enriched subcategory of
\(\operatorname{Fun}_{\mathcal C}(K,\mathcal C)^{\mathrm{op}}\)
whose vertices are retracts of covariant representables. This specifies the meaning of “idempotent completion”; no larger notion of enriched Cauchy completion is being substituted.

**Proof of \(1\Rightarrow2\).** Call a higher category nonempty when it admits a map from \(\mathrm{pt}\). A higher category with no vertices is initial. For every finite \(k\),
\[
X\ne\varnothing\quad\Longleftrightarrow\quad\tau_kX\ne\varnothing.
\tag{3.4}
\]
Indeed, \(\tau_k\varnothing=\varnothing\), while a map \(\mathrm{pt}\to X\) induces a map \(\mathrm{pt}\to\tau_kX\).

The nonemptiness of a formula (3.2), evaluated on a diagram whose vertex values are all nonempty, is independent of the diagram. This follows by induction on the formula:

- Every vertex evaluation is nonempty; a constant has its fixed nonemptiness value.
- A finite Gray tensor is nonempty exactly when all its factors are nonempty. Maps from \(\mathrm{pt}\) tensor to a map from \(\mathrm{pt}\), and a tensor with an initial factor is initial because the tensor preserves colimits separately.
- A colimit is nonempty exactly when at least one value in its defining diagram is nonempty. Such a value maps into the colimit. If every value is initial, their colimit is initial.

Apply the comparison in condition 1 to the terminal diagram \(\mathbf1\). Its limit is \(\mathrm{pt}\); hence (3.4) implies that \(G_K(\mathbf1)\) is nonempty. Every value \(R(w)\) is also nonempty: the summand \(K(w,w)\) has the vertex \(\operatorname{id}_w\). The preceding induction therefore implies that \(G_K(R)\) is nonempty. The comparison
\[
G_K(R)\longrightarrow\mathcal E(\mathbf1,R)
\]
supplies a vertex of \(\mathcal E(\mathbf1,R)\), namely a map of weights
\[
s:\mathbf1\longrightarrow R.
\]
The unique map \(q:R\to\mathbf1\) satisfies \(qs\simeq\operatorname{id}_{\mathbf1}\), since \(\mathbf1\) is terminal. This is the required retraction. Notice that this argument needs no lifting claim about vertices of geometric realizations.

**Proof of \(2\Leftrightarrow3\).** At a vertex \(w\), the section \(s_w\) selects a summand of
\(\coprod_vK(v,w)\). Naturality along a 1-cell preserves that summand index. Consequently the selected index is constant on each connected component. It selects a vertex \(j_\lambda\) in that component, because a selected vertex of \(K(j_\lambda,w)\) is a 1-cell \(j_\lambda\to w\). Thus the restriction of \(s\) factors through \(R_{j_\lambda}\), giving condition 3. Conversely, the finitely many componentwise sections assemble into a section of \(R\to\mathbf1\).

**Proof of \(3\Leftrightarrow4\).** Enriched Yoneda gives
\[
\mathcal E(R_v,F)\simeq F(v).
\tag{3.5}
\]
If \(\mathbf1\) is a retract of \(R_j\), then it defines a vertex \(e\) in the enriched idempotent completion. Its enriched hom to an original vertex \(v\) is
\[
\operatorname{Hom}(e,v)
=\mathcal E(R_v,\mathbf1)
\simeq\mathrm{pt}.
\]
The same conclusion holds for retracts of original vertices, so \(e\) is initial. Conversely, the presheaf defining an initial vertex of this completion has terminal value at every original vertex, by (3.5); it is therefore the terminal weight and is a retract of a representable.

**Proof of \(3\Rightarrow1\), with the construction.** Choose retractions on the connected components:
\[
\mathbf1_\lambda
\xrightarrow{s_\lambda}R_{j_\lambda}
\xrightarrow{q_\lambda}\mathbf1_\lambda,
\qquad q_\lambda s_\lambda\simeq1.
\tag{3.6}
\]
The split idempotent \(s_\lambda q_\lambda\) corresponds under enriched Yoneda to a coherent idempotent
\(e_\lambda:j_\lambda\to j_\lambda\).
Precomposition with this idempotent on
\(\mathcal E(R_{j_\lambda},D)\simeq D(j_\lambda)\)
is \(D(e_\lambda)\). Moreover, (3.6) identifies
\(\mathcal E(\mathbf1_\lambda,D)\)
with its splitting. Define that splitting by the colimit
\[
E_\lambda(D)=
\operatorname*{colim}
\left(
D(j_\lambda)\xrightarrow{D(e_\lambda)}
D(j_\lambda)\xrightarrow{D(e_\lambda)}
D(j_\lambda)\xrightarrow{D(e_\lambda)}\cdots
\right).
\tag{3.7}
\]
The coherences in (3.6) supply the coherent idempotent data in this telescope. Its splitting property follows by applying a representable mapping-space functor: the resulting limit of repeated split idempotents is the image of the splitting. Equivalently, this is the usual splitting of coherent idempotents by colimits; see [Lurie, *Higher Topos Theory*, §4.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf).

There are natural equivalences
\[
\lim_KD\simeq\prod_\lambda E_\lambda(D).
\tag{3.8}
\]
Set
\[
G_K(D)=\bigotimes_\lambda E_\lambda(D).
\tag{3.9}
\]
Because Gray tensor preserves colimits separately, (3.9) is a colimit of finite Gray tensors of the selected vertex values \(D(j_\lambda)\). Its comparison to (3.8) is the iterated Gray-to-cartesian comparison, which \(\tau_1\) inverts. For empty \(K\), use \(G_K=\mathrm{pt}\). This proves condition 1. \(\square\)

For an ordinary indexing category with no nonidentity idempotents, condition 4 says exactly that every connected component has an initial vertex. In a connected positive case the construction is an evaluation or a splitting of an idempotent on an evaluation. Several connected components introduce a finite product, for which Gray tensor supplies the stated comparison.

The enriched condition is necessary. For example, the free 2-cell shape \(D^2\) has \(\tau_1D^2\simeq D^1\), whose initial vertex does not give an initial vertex for the enriched shape. Take the diagram with values \(D(0)=\mathrm{pt}\), \(D(1)=D^1\), the two arrows selecting 0 and 1, and the 2-cell selecting \(0\to1\). Its conical pseudolimit is empty: a cone would require a vertex equivalent to both 0 and 1 in \(D^1\). All vertex values are nonempty, so the necessity proof rules out a formula of type (3.2) for this enriched shape.

#### 3.3. Pullbacks have no such construction

**Corollary 3.2.** There is no fixed formula using colimits and finite Gray tensors, with a natural comparison to pullback, whose image under any fixed \(\tau_k\), \(k\ge0\), is an equivalence for all cospans.

**Proof.** Compare these two cospans:
\[
\mathrm{pt}\longrightarrow\mathrm{pt}\longleftarrow\mathrm{pt},
\qquad
\mathrm{pt}\xrightarrow{0}\{0,1\}\xleftarrow{1}\mathrm{pt}.
\]
All six vertex values are nonempty. The first pullback is \(\mathrm{pt}\), so its proposed approximation must be nonempty by (3.4). The nonemptiness induction in Theorem 3.1 forces the approximation to the second cospan to be nonempty as well. But the second pullback is empty, so it cannot even receive the required comparison. \(\square\)

This obstruction already uses discrete categories. Increasing \(k\) cannot remove it.

There is also an obstruction for the broader class of all functors preserving geometric realizations. For a nontrivial discrete group \(H\), the simplicial cospan
\[
\mathrm{pt}\longrightarrow H^n\longleftarrow\mathrm{pt}
\]
selecting identity tuples has levelwise pullback \(\mathrm{pt}\). Its realization is
\(\mathrm{pt}\to BH\leftarrow\mathrm{pt}\), with pullback \(\Omega BH\simeq H\). For this last identity, the bar construction \(EH\) is contractible by its extra degeneracy, and its projection to \(BH\) has homotopy fiber the discrete space \(H\). Replacing the contractible total space by \(\mathrm{pt}\) gives the asserted loop-space fiber.

Thus pullback fails to preserve geometric realizations already on spaces. If \(G\) preserved geometric realizations and \(\tau_kG\) were naturally equivalent to pullback, then \(\tau_kG\) would preserve these realizations because \(\tau_k\) is a left adjoint. On the displayed space-valued diagrams this contradicts the calculation. This supplies a separate obstruction when “left-adjoint counterpart” is interpreted through preservation of colimits.

#### 3.4. A finite counterexample to preservation by \(\tau_1\)

**Proposition 3.3.** The functor \(\tau_1\) does not preserve all pullbacks.

Let \(D^2\) be the free strict 2-category
\[
f,g:0\longrightarrow1,
\qquad\alpha:f\Rightarrow g,
\]
and let \(i_f,i_g:D^1\to D^2\) select the two boundary arrows. Then
\[
D^1\times_{D^2}D^1\simeq\{0,1\}.
\tag{3.10}
\]
Indeed, \(D^2\) has no nonidentity equivalences. The two endpoints therefore match, whereas the putative arrow between them would require an invertible 2-cell from \(f\) to \(g\). There is none.

In contrast, \(\tau_1D^2\simeq D^1\), and both \(\tau_1i_f\) and \(\tau_1i_g\) are equivalences. Hence
\[
\tau_1(D^1\times_{D^2}D^1)\simeq\{0,1\},
\qquad
\tau_1D^1\times_{\tau_1D^2}\tau_1D^1\simeq D^1.
\tag{3.11}
\]
The comparison is not full: it misses the arrow from 0 to 1. These are pullbacks in the ambient infinity-category, not lax comma categories.

#### 3.5. The exact largest class of bases

**Theorem 3.4.** For \(C\in\mathcal C\), the following are equivalent:
\[
\begin{split}
&\tau_1(A\times_CB)\longrightarrow
\tau_1A\times_{\tau_1C}\tau_1B
\text{ is an equivalence for every }A\to C\leftarrow B;\\
&C\in\mathrm{Cat}_1.
\end{split}
\tag{3.12}
\]
Thus \(\mathrm{Cat}_1\) is exactly the largest class specified by a condition on the base alone. Particular pullbacks over other bases can still be preserved.

**Proof of sufficiency.** We use the following descriptions of the finite reflectors:
\[
\operatorname{Hom}_{\tau_1A}(a,a')
\simeq\tau_0\operatorname{Hom}_A(a,a'),
\tag{3.13}
\]
for vertices originally in \(A\), and \(A\to\tau_1A\) is essentially surjective on vertices. These follow by changing the cartesian enrichment along groupoid completion and then completing the enriched category, as in the construction behind [Goldthorpe, Lemma 3.0.3](https://arxiv.org/pdf/2307.00442).

Groupoid completion \(\tau_0\) preserves pullbacks over spaces. For the inductive model this is [Goldthorpe, *Sheaves of \((\infty,\infty)\)-categories*, Proposition 3.5.8](https://arxiv.org/html/2403.06926v4), with \(r=0\), \(r'=\infty\), and underlying topos \(\mathcal S\).

Suppose \(C\in\mathrm{Cat}_1\). A vertex of \(P=A\times_CB\) can be written
\(p=(a,b,u)\), where \(u:fa\simeq gb\) is an equivalence in \(C\). For another such vertex \(p'=(a',b',u')\),
\[
\operatorname{Hom}_P(p,p')\simeq
\operatorname{Hom}_A(a,a')
\times_{\operatorname{Hom}_C(fa,gb')}
\operatorname{Hom}_B(b,b'),
\tag{3.14}
\]
using the maps
\(\alpha\mapsto u'f(\alpha)\)
and
\(\beta\mapsto g(\beta)u\).
The middle hom is a space, so applying \(\tau_0\) to (3.14) produces the hom-space of
\(\tau_1A\times_C\tau_1B\). This proves full faithfulness using (3.13). Every vertex of the latter pullback is equivalent to one using vertices originally in \(A\) and \(B\); its matching equivalence already lies in \(C\). This proves essential surjectivity.

**Proof of necessity.** Let \(K=c_1C\) be the maximal \((\infty,1)\)-subcategory: retain every vertex and 1-cell, and retain only invertible higher cells. The inclusion \(j:K\to C\) is a monomorphism in the ambient infinity-category. To see this, for every \(T\), the map
\(\operatorname{Map}(T,K)\to\operatorname{Map}(T,C)\)
identifies its source with the union of the components represented by functors which take every cell of dimension at least 2 to an invertible cell. In particular,
\[
K\times_CK\simeq K.
\]
If all pullbacks over \(C\) are preserved, the comparison for this self-pullback shows that
\[
p:K\longrightarrow\tau_1C
\]
is a monomorphism in \(\mathrm{Cat}_1\).

This map is surjective on equivalence classes of vertices and of 1-cells. For 1-cells, (3.13) says that each component of a reflected hom-space has a representative that was a vertex of the original hom category. Completing the enriched category does not change hom-spaces between original vertices, and every new choice of vertex is equivalent to an original one. Thus \(p\) induces surjections on \(\pi_0\operatorname{Map}(D^0,-)\) and \(\pi_0\operatorname{Map}(D^1,-)\). A monomorphism of spaces which is surjective on components is an equivalence. The maps on these two mapping spaces are therefore equivalences. Taking the fibers of the arrow-space map over pairs of vertices proves full faithfulness; the vertex-space map proves essential surjectivity. Consequently \(p\) is an equivalence.

If \(C\notin\mathrm{Cat}_1\), choose a noninvertible cell \(\alpha\) of least dimension \(n\ge2\) and its classifying map \(D^n\to C\). All proper faces of dimension at least 2 map to invertible cells. Pulling \(j\) back along this globe therefore gives
\[
D^n\times_CK\simeq\partial D^n.
\tag{3.15}
\]
The top generator is excluded and every boundary cell is retained. A free globe has no nontrivial whiskerings of its top generator that could introduce a different invertibility test.

Since \(p\) is an equivalence, preservation of (3.15) would imply that
\(\tau_1\partial D^n\to\tau_1D^n\)
is an equivalence. But
\[
\tau_1D^n\simeq D^1,
\qquad
\tau_1\partial D^n\simeq\Sigma S^{n-2}.
\tag{3.16}
\]
Here \(\Sigma X\) has two vertices, hom \(X\) from 0 to 1, terminal identity homs, and empty hom from 1 to 0. The globes and their boundaries are iterated suspensions; see [Campion, Definition 1.14](https://arxiv.org/pdf/2311.00205). Groupoid completion of a globe is contractible, while groupoid completion of its boundary is a sphere, by the corresponding suspension calculation. Equation (3.13) gives (3.16). The map on the hom from 0 to 1 is \(S^{n-2}\to\mathrm{pt}\), which is not an equivalence. This contradiction proves necessity. \(\square\)

**The two models.** The coinductively complete model is a reflective full subcategory of the inductive model, by Campion's Definition 1.33. Its inclusion preserves pullbacks. Its finite reflectors \(\tau_k\) agree with the restrictions of the inductive reflectors, because \(\mathrm{Cat}_k\) is a full subcategory of both models. The sufficiency result therefore restricts to the coinductively complete model; the core-and-globe necessity proof applies there too. Goldthorpe's Proposition 3.5.8 is used only for the inductive model. No identification of coinductive completion with the limit of the finite localization tower is needed.

#### 3.6. An exact test for an individual pullback

Theorem 3.4 quantifies over all cospans over one base. For a particular cospan, the following test describes the complete class of preserved pullbacks without requiring its base to belong to \(\mathrm{Cat}_1\).

**Theorem 3.5.** Fix \(f:A\to C\) and \(g:B\to C\). The comparison
\[
\tau_1(A\times_CB)\longrightarrow
\tau_1A\times_{\tau_1C}\tau_1B
\]
is an equivalence if and only if both conditions hold.

**Matching equivalences.** For every original vertex \(a\in A\), original vertex \(b\in B\), and equivalence
\(v:fa\simeq gb\) in \(\tau_1C\), there are original vertices \(a_0,b_0\), an equivalence \(u:fa_0\simeq gb_0\) already in \(C\), equivalences
\[
r:a_0\simeq a\text{ in }\tau_1A,
\qquad
s:b_0\simeq b\text{ in }\tau_1B,
\]
and a path
\[
v\,f(r)\simeq g(s)\,u
\]
in the appropriate hom-space of \(\tau_1C\).

**Hom categories.** For each pair of triples
\(p=(a,b,u)\), \(p'=(a',b',u')\)
whose matching equivalences already lie in \(C\), put
\[
U=\operatorname{Hom}_A(a,a'),\quad
V=\operatorname{Hom}_B(b,b'),\quad
T=\operatorname{Hom}_C(fa,gb'),
\]
with maps to \(T\) as in (3.14). The map of spaces
\[
\tau_0(U\times_TV)
\longrightarrow
\tau_0U\times_{\tau_0T}\tau_0V
\tag{3.17}
\]
must be an equivalence.

**Proof.** Every vertex of the reflected pullback is equivalent to one whose two entries are original vertices. The first condition says precisely that such a vertex is equivalent to the image of an original matching triple. Thus it is essential surjectivity, expressed using the supplied cospan. Equations (3.13) and (3.14) identify the map on each hom-space with (3.17). The second condition is therefore full faithfulness. These two properties are necessary and sufficient for equivalence of infinity-categories. \(\square\)

The test involves newly available equivalences between endpoint images and the classifying spaces of specified hom-category pullbacks. It does not assert that dimensions alone determine preservation, or that these tests form a finite decision procedure.

### 4. Verification and completion

The mathematical proofs above cover every question in the supplied note. The fallback Q4 follows from Theorems 1.2 and 1.5.

The accompanying evidence archive supplies two complete Python programs, requiring Python 3.10 or later and no third-party packages:

- verify_gray_cartesian_locality.py checks the Gray-square markings through dimension 5, the arrow and cospan examples, the finite pullback counterexample, the walking-idempotent equation, and 25 cup-product sharpness witnesses with \(1\leq p,q\leq5\).
- q2_verify.py independently enumerates the canonical weight maps for the arrow, every strict marking addition for the cospan, the arrow cotensor, and a finite strict 2-category whose 1-cells are invertible but whose 2-cells are not all invertible.

The first program also checks 2,044 simplicial face identities for the nerve of the cyclic group of order two, used in the geometric-realization obstruction. Its stated realized loop-space calculation uses the mathematical identity \(\Omega BH\simeq H\); the program does not infer this topological identity from the finite enumeration.

Both programs completed with all assertions passing. Their JSON results are included. These computations verify the displayed finite examples; the general classification theorems are established by the written proofs, not by finite testing.

The criteria in Sections 1–3 are necessary and sufficient. They do not assert a terminating equivalence-testing algorithm for arbitrary presentations of higher categories.

## Verification (2026-12-15, thread "Process new researcher responses")

**Verdict: accepted. Q1–Q3 are answered in full (Q4 not needed).**

- *Scripts.* The evidence zip is in `tools/researcher-checks/gray-cartesian-locality-classes-evidence.zip`. I copied it to a separate run directory and ran both checkers with `python3 -B` from there; both exit 0 (`verify_gray_cartesian_locality.py`: the finite examples, nerve identities and the cospan obstruction; `q2_verify.py`: the marking and arrow-evaluation calculations). The general theorems are paper proofs with literature citations, which I checked at argument level.
- *Q1, exact criterion (Theorem 1.1).* In complicial models, κ_{A,W} is the identity on X × Y plus exactly the markings E_n = (marked in the product) ∖ (marked in the Gray tensor of Ozornova–Rovelli–Verity): pairs (x, y) with both marked but, for some split n = p + q with p, q > 0, x|[0,p] and y|[p,n] both unmarked. So B is κ_{A,W}-local iff every map A ⊗ W → B inverts those simplices. The steps (OVR Gray tensor represents the derived tensor; product of fibrant models is the derived product; marking pushouts are cofibrations; a marking adjunction has contractible or empty extension space) are standard and correctly cited; the coinductive case goes through the reflector.
- *Q1(a) (Theorem 1.2).* A is a space ⟺ κ_{A,I} is an equivalence ⟺ κ_{I,A} is ⟺ κ_{A,W} is for all W. So **"groupoid" is exactly the class of A whose Gray and cartesian products with the interval agree**.
- *Q1(b–c) (Theorems 1.3, 1.4, 1.6).* If every cell of A below dimension p and of W below q is invertible, every (p+q−1)-category target is local, sharply. If A ∈ Cat_j, W ∈ Cat_ℓ, then A ⊗ W ∈ Cat_{j+ℓ} and locality depends only on the (j+ℓ)-core c_{j+ℓ}B (not on τ_{j+ℓ}B), with j + ℓ optimal; with only upper bounds, Cat_1 targets are the most that is guaranteed. Without upper bounds no finite cutoff need exist. For A, W ∈ Cat_1 (Theorem 1.5): B is local iff every A ⊗ W → c₂B inverts all interchange 2-cells.
- *Q2 (Theorems 2.1–2.3, Cor. 2.4).* For marked lax limits over a finite computad with markings M ⊆ M′, two explicit weight diagrams P, Q decide everything: τ_k of every comparison is an equivalence iff τ_k of the two maps a, b is; the local targets are exactly those B with B^{𝓔(P,P)} → B^{𝓔(Q,P)} and B^{𝓔(P,Q)} → B^{𝓔(Q,Q)} equivalences; discrete targets are all local iff Bool is iff all spaces are iff π₀a, π₀b are bijections. Same for marked cotensors.
- *Q3 (Theorems 3.1, 3.4, 3.5).* A fixed colimit-of-Gray-tensors approximation to lim_K with a τ_k-equivalence comparison exists iff each connected component of the idempotent completion of K has an initial vertex (then k = 1 suffices). Pullbacks have none, already for discrete cospans. τ₁ preserves every pullback over C iff C ∈ Cat_1 (counterexample D¹ ×_{D²} D¹ = {0, 1}); individual pullbacks have an exact test.
- *Consequences (S49(i)(3), owner: thread "Remove vestigial design elements"; input to thread "Derive L-× by defining grpd_k as local").* (1) Theorem 1.2 makes `grpd` definable as a locality condition on the *source*: A is a groupoid iff κ_{A,I} : A ⊗ I → A × I is an equivalence; with Theorem 1.3, the expected `grpd_k` analogue is a first-noninvertible-dimension condition, and Theorem 1.4 says the matching target condition is on the core c_{j+ℓ}B, not the truncation. (2) Theorem 1.5 gives the exact L-× criterion for two (∞,1)-category factors: invert the interchange 2-cells in c₂B. (3) Q3 shows products (Gray tensors) are essentially the only finite limits with a lax left-adjoint counterpart, so there is no analogous rule for pullbacks. No follow-up prompt from this thread.
