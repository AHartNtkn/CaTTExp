# Does finite descent imply descent along truncation units?

## Setting and definitions

All categories are (∞,1)-categories. Fix an (∞,1)-category 𝒞 with finite limits and finite colimits.

- **Finite descent.** A colimit X = colim_{k∈K} D_k is *van Kampen* if the functor 𝒞/X → lim_{k∈K^op} 𝒞/D_k (pull back along the legs) is an equivalence. 𝒞 has *finite descent* if every colimit over a finite (∞,1)-category K, i.e. one with finitely many nondegenerate simplices, is van Kampen. Equivalently: finite colimits are universal (stable under pullback), and families over the pieces glue uniquely along finite colimits.
- **Truncations.** For n ≥ −2, an object T is *n-truncated* if Map(W, T) is an n-truncated space for every W. A map is n-truncated if it is n-truncated as an object of the slice. Assume 𝒞 has *n-truncations*: the full subcategory 𝒞_{≤n} is reflective for every n, with unit u_n : Y → τ_{≤n}Y.
- **Truncation descent, TD(n).** For every object Y, base change along u_{n+1} : Y → τ_{≤n+1}Y restricts to an equivalence

  (n-truncated maps over τ_{≤n+1}Y)  ≃  (n-truncated maps over Y).

In an ∞-topos TD(n) holds for every n: n-truncated maps are classified by an (n+1)-truncated object (Lurie, *Higher Topos Theory*, §6.1.6 and §6.5.1; Rasekh, *A theory of elementary higher toposes*, arXiv:1805.03805, Thm 3.60, the sub-universe of n-truncated objects is (n+1)-truncated). Every proof I know goes through an object classifier (a universe) for n-truncated maps, or through descent along all small colimits (geometric realisations of Čech nerves). Rasekh's construction of (−1)-truncations by iterated joins (arXiv:1812.10527, Thm 2.29) uses only finite colimits and a sequential colimit, but his descent results also assume universes.

In what follows, 𝒞 is **not** assumed to have object classifiers, local cartesian closure, a subobject classifier, or infinite colimits of any kind.

## Questions

**Question 1 (main).** Let 𝒞 have finite limits, finite colimits, finite descent and n-truncations for every n. Does TD(n) hold for every n ≥ −2? Either
(a) prove TD(n) for all n from these hypotheses alone; or
(b) give a 𝒞 satisfying the hypotheses in which TD(n) fails for some n. Then state the weakest additional hypothesis *of descent type* that restores TD(n) for all n, where "descent type" means: a class 𝒦 of diagram shapes (and, if needed, a class of maps to be descended) together with the requirement that colimits of shape in 𝒦 are van Kampen for that class. Candidates are sequential colimits, geometric realisations of Čech nerves of effective epimorphisms, or the (n+2)-skeleta of such Čech nerves restricted to n-truncated maps. Prove that the hypothesis you give suffices, and show by an example that finite descent alone does not.

**Question 2 (fallback, only if Question 1 resists).** Settle TD(−1) under the hypotheses of Question 1: descent of (−1)-truncated maps (monomorphisms) along u_0 : Y → τ_{≤0}Y. If a counterexample to Question 1 exists, say whether it already fails TD(−1).

## What is known to me

- In any 𝒞 as above, u_{n+1} is (n+1)-connected in the sense that its diagonal tower is, and n-connected maps are stable under base change wherever pullbacks preserve the relevant colimits (Rasekh, arXiv:1812.10527, Lemma 3.30 and Cor. 3.36, both stated with universes available).
- Finite descent gives, for each finite cell-attachment presentation, unique extension of n-truncated families across attached cells of dimension ≥ n+3. So TD(n) would follow if τ_{≤n+1}Y were the colimit of a finite (or sequential) cell-attachment tower on Y with the cell-attachment colimits van Kampen. The obstruction is identifying that colimit with τ_{≤n+1}Y without an object classifier.
- A model with finite limits, finite colimits, finite descent and truncations, but without initial algebras for some polynomial-type signatures, is the (∞,1)-category of eventually-connected sequences of maps of spaces. TD(n) holds there, so it is not a counterexample to Question 1.

# Researcher Response 1

## Truncation descent: consolidated research and finite-image theorem

**Date:** 14 December 2026.

**Status: the original problem is not fully resolved.** This report does not prove all TD(n), does not provide a counterexample satisfying the original hypotheses, and does not settle essential surjectivity in the general TD(−1) case. It does prove full faithfulness in TD(−1), together with a stronger structural theorem: finite van Kampen descent alone constructs pullback-stable images in every slice by a fixed finite formula.

The report supersedes the earlier suggestions that the image construction required a global zero-truncation, that the arrow-category counterexample still awaited a closure lemma, or that an embedding into a genuine infinity-topos might supply the missing argument. The image construction is now proved. The proposed arrow closure and the proposed general embedding are now ruled out. These are conclusions about the indicated constructions; neither is a counterexample to the original TD assertion.

## Exact scope of the results

| Assertion | Status and location |
|---|---|
| TD(−2) | Proved, Part I. |
| Global m-truncation units are left orthogonal to m-truncated maps | Proved, Part I. This alone does not prove pullback stability. |
| Finite van Kampen descent gives subterminal reflection in every slice, commuting with pullback | Proved by a fixed finite construction, Part II. No global truncation is needed. |
| Pullback along a global zero-truncation unit is fully faithful on subobjects | Proved under the original hypotheses, Part II. |
| Global zero-truncation commutes with closed reflection along a global subterminal | Proved, Part II, Section 8. |
| Essential surjectivity in TD(−1) | Unresolved in this report. Its exact image comparison and an equivalent monic-point condition are given in Part V. |
| TD(−1) when every mono is complemented, or when finite lists of monos have represented zero-truncated univalent classifiers | Proved, Part III. |
| TD(−1) from universal effective quotients of the images of diagonals | Proved, Part III; these particular quotients are the added assumption. |
| All TD(n) from universal effective groupoid realizations | Proved, Part I. |
| All TD(n) from sequential van Kampen colimits in addition to finite descent | Proved, Part I. This is sufficient, not established as necessary or weakest. |
| Every truncated presheaf carrying finite colimits to limits is truncation-local | Disproved by explicit examples, Part IV. |
| A representable diagonal and a univalent relatively representable selected family repair that presheaf claim | Disproved by the nilpotent-double-cover example, Part IV. |
| Full finite arrow closure of all identity arrows and a zero arrow over an effective epimorphism can supply the proposed counterexample | Disproved: that closure is the entire arrow category, Part IV. |
| Ordinary Ind-completion preserves finite van Kampen descent | Disproved for every nondegenerate small finitely complete and finitely cocomplete source, Part IV. |
| Every category satisfying the original axioms embeds by a finite-exact functor into a genuine infinity-topos | Disproved by a small cofinite-filter example, Part IV. The example itself satisfies TD. |

## The remaining comparison

Let \(u:Y\to T=\tau_{\le0}Y\), and let \(U\hookrightarrow Y\) be a monomorphism. Part II constructs the image

\[
V=\operatorname{im}(U\longrightarrow T)\hookrightarrow T
\]

and proves that it is the only possible descended subobject. The unresolved assertion is

\[
U\longrightarrow Y\times_T V\quad\text{is an equivalence.}
\tag{R}
\]

All existence, uniqueness, and pullback-stability assertions about the image in this formula are proved. The missing assertion is its equality with the original subobject after pullback. A sufficient further condition is that the diagonal \(Y\to Y\times_TY\) have full image. That condition has not been derived from the original axioms here.

The phrase “unresolved” describes the result of this investigation. It is not a claim that a literature-wide impossibility or independence theorem has been established.

## Verification and files

The categorical arguments are written proofs. The companion program `verify_truncation_descent_acyclic_complex.py` verifies the explicit permutation representation, the integral cellular boundary and its inverse, and the cellular calculation after killing the distinguished loop. Its output is `truncation_descent_acyclic_certificate.json`. It does not claim machine verification of the topological or infinity-categorical deductions.

## Part I. Basic reductions and sufficient descent hypotheses

## 1. Notation and the statement being tested

Write

\[
\mathcal T_n(X)=(\mathcal C_{/X})_{\le n}
\]

for the full ∞-subcategory of the slice whose members are n-truncated maps to X. Write

\[
L_m=\tau_{\le m},\qquad u_X:X\longrightarrow L_mX
\]

when the truncation level m is fixed. All truncation levels in this document are external finite integers.

The question is whether

\[
u_Y^*:\mathcal T_n(L_{n+1}Y)\longrightarrow\mathcal T_n(Y)
\tag{TD(n)}
\]

is an equivalence.

An equivalence here must include essential surjectivity and equivalences on mapping spaces. An identification of isomorphism classes of families would not suffice.

## 2. What follows from the global reflection alone

### Proposition 2.1: orthogonality of the unit

Suppose C has finite limits and a global m-truncation reflector. Then

\[
u_Y\perp p
\]

for every m-truncated map p. Orthogonality means that every specified commutative square from u_Y to p has a contractible space of fillers.

**Proof.** Consider a square with right side p:E→B and bottom side b:L_mY→B. Form

\[
E'=L_mY\times_BE.
\]

The map E'→L_mY is m-truncated, since truncation of maps is preserved by pullback. Its target is m-truncated. Closure of m-truncated maps under composition therefore implies that E' is an m-truncated object.

The original square is equivalently a map a:Y→E' whose composite to L_mY is u_Y. By the adjunction, both vertical maps in

\[
\begin{array}{ccc}
\operatorname{Map}(L_mY,E')&\longrightarrow&\operatorname{Map}(L_mY,L_mY)\\
\downarrow&&\downarrow\\
\operatorname{Map}(Y,E')&\longrightarrow&\operatorname{Map}(Y,L_mY)
\end{array}
\]

are equivalences. Taking homotopy fibers over the identity and u_Y gives an equivalence between the space of sections of E'→L_mY and the space of lifts of u_Y to E'. The homotopy fiber of this equivalence over the specified lift a is contractible. This is the required filler space. ∎

Neither finite colimits nor finite descent was used.

This proposition establishes connectedness if “m-connected” is defined by left orthogonality to m-truncated maps. It does **not**, by itself, establish any of the following statements:

- arbitrary pullbacks of u_Y retain that orthogonality;
- its iterated diagonals satisfy the expected lower connectedness conditions;
- u_Y is an effective epimorphism;
- n-truncated maps over Y descend to L_{n+1}Y.

Part II subsequently proves pullback stability at the monomorphism level, including the full relative (−1)-truncation factorization system. It does not prove the corresponding higher orthogonality, the expected diagonal connectivity of positive-level units, or their effective-epimorphism property. This document does not assert that these further claims are false.

### Proposition 2.2: the bottom truncation level

TD(−2) holds in every category with the required pullbacks and truncation unit.

**Proof.** A (−2)-truncated map is an equivalence. For each base X, the full subcategory of C/X consisting of equivalences is equivalent to the terminal ∞-category: every such map is a terminal object of C/X. Pullback induces an equivalence between these terminal ∞-categories. ∎

## 3. Corrections to the cited argument

The relevant results in Rasekh's *An Elementary Approach to Truncations*, arXiv:1812.10527v2, are stated under the assumptions collected in Remark 3.2, including local cartesian closure, a subobject classifier, and sufficient universes. Corollary 3.36 proves base-change stability using slice truncations and the preceding comparison result. These assumptions are stronger than those in the question. [R]

Theorem 3.60, on the truncation level of the sub-universe, and Corollary 3.62, giving the desired slice equivalence, are in that truncations paper. The attachment attributes Theorem 3.60 to arXiv:1805.03805; that attribution should be corrected. [R]

Proposition 2.1 above extracts the global-unit orthogonality argument without those extra hypotheses. The base-change and diagonal assertions are not thereby extracted. Consequently, the first bullet under “What is known to me” cannot be used as an established theorem in the proposed weaker setting solely on the strength of those citations.

## 4. The canonical proposed descended map

For an n-truncated map p:E→Y, put m=n+1. The natural candidate is

\[
\overline p=L_mp:L_mE\longrightarrow L_mY.
\tag{4.1}
\]

To use this construction, one must establish both that the right vertical map below is n-truncated and that the square is a pullback:

\[
\begin{array}{ccc}
E&\xrightarrow{u_E}&L_mE\\
\downarrow p&&\downarrow L_mp\\
Y&\xrightarrow{u_Y}&L_mY.
\end{array}
\tag{4.2}
\]

One must also identify L_m(Y×_{L_mY}F) with F for each n-truncated F→L_mY, to verify the other composite of the proposed inverse.

These assertions hold in an ∞-topos. They are the assertions that still need justification under the original assumptions. Naming (4.1) does not establish them, and assuming that truncation has this relative exactness would assume the substantive part of the proposed proof.

No claim is made here that the single assertion TD(n), without further hypotheses or the other truncation levels, necessarily implies formula (4.1).

## 5. An exact presheaf reduction

The role of classifiers can be stated without assuming that a classifier is an object of C.

For j=0,1, define a space-valued presheaf

\[
\mathscr F_n^j(X)
=\operatorname{Fun}([j],\mathcal T_n(X))^{\simeq},
\tag{5.1}
\]

where the superscript denotes the maximal ∞-groupoid. For j=0 this records families and equivalences between them. For j=1 it also records arrows between families, with equivalences between such arrows.

### Proposition 5.1

Under finite descent:

1. Both presheaves in (5.1) send finite colimits to limits of spaces.
2. Their values are (n+1)-truncated spaces.

**Proof of 1.** Finite descent gives

\[
\mathcal C_{/X}\simeq\lim_{k\in K^{op}}\mathcal C_{/D_k}
\]

for a finite colimit X=colim D. This equivalence restricts to truncated maps. Pullbacks preserve truncated maps in one direction. In the other direction, mapping spaces into a compatible family are limits of the corresponding mapping spaces in the slices; a limit of n-truncated spaces is n-truncated. Thus

\[
\mathcal T_n(X)\simeq\lim_{k\in K^{op}}\mathcal T_n(D_k).
\]

Both Fun([j],−) and the maximal-groupoid functor preserve limits, proving the assertion.

**Proof of 2.** Mapping spaces in T_n(X) are n-truncated, directly from the definition of a truncated object in a slice. Mapping spaces in its arrow category are homotopy pullbacks of the form

\[
\operatorname{Map}(A,A')
\times_{\operatorname{Map}(A,B')}
\operatorname{Map}(B,B'),
\]

and are therefore n-truncated too. The loop spaces of either maximal groupoid are the equivalence subspaces of these mapping spaces, so the groupoids are (n+1)-truncated. For n=−2 the categories in question are terminal, which handles that boundary case directly. ∎

### Proposition 5.2

Fix n. If both maps

\[
\mathscr F_n^j(L_{n+1}Y)\longrightarrow\mathscr F_n^j(Y),
\qquad j=0,1,
\]

are equivalences for every Y, then TD(n) holds.

**Proof.** The j=0 equivalence gives essential surjectivity. For two chosen families, the mapping space between them is the homotopy fiber of the source-target map from the arrow groupoid to the product of object groupoids. The j=0 and j=1 equivalences identify these fibers, giving full faithfulness. ∎

The following proposed general principle is false:

> Every finite-colimit-to-limit presheaf with (n+1)-truncated values inverts the units of L_{n+1}.

Part IV gives explicit counterexamples, including one equipped with a relatively representable univalent family and a representable diagonal. The presheaves in (5.1) classify the full class of all truncated arrows. Whether that completeness, together with the stated axioms, forces the required locality is not established here.

## 6. A sufficient descent hypothesis: groupoid quotients

### Theorem 6.1

Suppose C has finite limits, disjoint universal finite coproducts, and effective universal geometric realizations of all groupoid objects. Then TD(n) holds for every n≥−2.

These are the ∞-pretopos exactness assumptions relevant here. The original finite descent assumption already supplies the coproduct condition.

**Proof.** Use the effective-epimorphism topology and its Yoneda embedding

\[
j:\mathcal C\longrightarrow\operatorname{Shv}(\mathcal C).
\]

The embedding is fully faithful and preserves finite limits. The ∞-pretopos truncation theorem says that its essential image is closed under ambient truncation factorizations; in particular,

\[
j(L_mX)\simeq\tau_{\le m}j(X).
\tag{6.1}
\]

These are the subcanonicity and truncation results in SAG, Corollary A.6.2.6 and Propositions A.6.7.4 and A.6.7.1. As usual, apply the small-site statement in a larger metatheoretic universe. No universe object in C is being assumed. [L]

Let p:E→Y be n-truncated and m=n+1. Since j preserves finite limits, j(p) is n-truncated. In the ambient ∞-topos, the truncation naturality square for j(p) is a pullback, and its right side is n-truncated. Equation (6.1) identifies its vertices and arrows with the image under j of (4.2). Full faithfulness and preservation of finite limits then imply that (4.2) is a pullback in C and that L_mp is n-truncated. This supplies essential surjectivity, with the explicit extension (4.1).

For full faithfulness, the slice embeddings induced by j are fully faithful. The ambient TD(n) equivalence identifies the mapping spaces between any two n-truncated maps over j(L_mY) with the mapping spaces between their pullbacks over j(Y). These are exactly the corresponding mapping spaces in the two slices of C. Hence u_Y^* is fully faithful, completing the proof. ∎

The ambient truncation-descent result used here is the usual ∞-topos theorem; Rasekh's Corollary 3.62 and Remark 3.64 give its slice-equivalence and pullback-square formulations. [R]

### Why the quoted ∞-pretopos theorem is applicable

The use of groupoid quotients is substantive. In the proof of closure under ambient truncation factorizations, the Čech nerve of an ambient intermediate truncated factor is shown, by induction on truncation level, to have its terms in the Yoneda image. Effectivity then realizes that groupoid in C. This returns the intermediate factor to the Yoneda image. Global reflectivity alone does not supply that realization. [L]

## 7. Sequential van Kampen colimits suffice

### Theorem 7.1

Suppose C has finite limits and finite van Kampen colimits. Assume additionally:

\[
\text{Every sequence }X_0\to X_1\to X_2\to\cdots
\text{ has a van Kampen colimit.}
\tag{SVK}
\]

Then TD(n) holds for every n≥−2.

**Proof.** There are three steps.

**Step 1: simplicial realizations exist and are van Kampen.**

The nerve \(N(\Delta^{op})\) is a countable simplicial set. Choose an increasing sequence of finite simplicial subsets \(K_i\) with union \(N(\Delta^{op})\). Here finite means finitely many nondegenerate simplices, as in the question's finite-colimit convention. For a simplicial diagram \(A_\bullet\), form

\[
X_i=\operatorname*{colim}_{K_i} A_\bullet|_{K_i}.
\]

These colimits exist by finite cocompleteness. Finite simplicial indexing sets need not themselves be infinity-categories; their colimits are built by finite cell attachments, so the assumed van Kampen pushouts give the corresponding finite descent statements as well. Set \(X=\operatorname*{colim}_iX_i\), using (SVK). Mapping into any test object identifies maps from \(X\) with compatible cones on all the restrictions, hence with cones on \(A_\bullet\). Thus \(X\simeq|A_\bullet|\).

The same exhaustion proves descent directly:

\[
\mathcal C_{/X}
\simeq\lim_i\mathcal C_{/X_i}
\simeq\lim_i\lim_{K_i^{op}}\mathcal C_{/A_k}
\simeq\lim_{(\Delta^{op})^{op}}\mathcal C_{/A_k}.
\]

The first equivalence is sequential van Kampen descent, and the second is finite van Kampen descent. The last equivalence expresses compatible diagrams on the union as the limit of the compatible diagrams on its finite simplicial subsets. The resulting realization is therefore van Kampen.

This argument does not assert that \(\Delta_{\le r}\) has a finite nerve: it has arbitrarily long nondegenerate chains of nonidentity maps. It uses finite simplicial subsets of the nerve instead. This is the usual finite-simplicial-set meaning of finite colimits; the general construction of colimits from pushouts and coproducts is also recorded in HTT §4.4.2. [H]

**Step 2: groupoid realizations are effective.**

Let G_• be a groupoid object. Its décalage diagram has

\[
(\operatorname{Dec}G)_r=G_{r+1}.
\]

Choose the consistent face convention that forgets an endpoint. The groupoid identities make Dec(G)→G a cartesian natural transformation. The décalage has a split augmentation to G_0, so

\[
|\operatorname{Dec}G|\simeq G_0.
\]

Since realization is van Kampen, the degree-zero comparison square is a pullback. Consequently,

\[
G_1\simeq G_0\times_{|G_\bullet|}G_0.
\]

The Segal equivalences identify all higher terms with the corresponding iterated fiber products. Hence G_• is the Čech nerve of G_0→|G_•|. Its realization is effective. It is universal because van Kampen colimits are universal.

**Step 3: apply Theorem 6.1.**

Finite van Kampen descent gives disjoint universal finite coproducts. Steps 1 and 2 supply effective universal groupoid quotients. The hypotheses of Theorem 6.1 are therefore satisfied. ∎

The theorem proves a sufficient hypothesis of exactly the requested descent type: the added shape is the sequential indexing category, and descent is required for all maps. It does not prove that this added hypothesis is necessary, or that finite descent alone fails.

## References

- **[R]** Nima Rasekh, *An Elementary Approach to Truncations*, arXiv:1812.10527v2, January 2020. Remark 3.2; Lemma 3.30; Corollary 3.36; Theorem 3.60; Corollary 3.62; Remark 3.64. <https://arxiv.org/pdf/1812.10527v2>
- **[L]** Jacob Lurie, *Spectral Algebraic Geometry*, Appendix A.6. Corollary A.6.2.6; Propositions A.6.7.1 and A.6.7.4. <https://people.math.harvard.edu/~lurie/papers/SAG-rootfile.pdf>
- **[H]** Jacob Lurie, *Higher Topos Theory*, §§4.4.2, 6.1, and 6.5.1. <https://www.math.ias.edu/~lurie/papers/HTT.pdf>



---

## Part II. Stable images from finite van Kampen descent

## Result and its consequence for the original problem

**Theorem.** Let \(\mathcal C\) have finite limits and van Kampen finite colimits. Then every slice \(\mathcal C_{/B}\) has a reflector onto its subterminal objects. These reflectors commute with arbitrary pullback. Equivalently, \(\mathcal C\) has a pullback-stable orthogonal factorization system whose right class consists of the monomorphisms.

The image of an arrow can be constructed using a fixed finite homotopy type, finite limits, and finite colimits. No truncation reflector, universe, local cartesian closure, sequential colimit, or groupoid quotient is used.

If global zero-truncation also exists, pullback along its unit

\[
u_Y:Y\longrightarrow\tau_{\leq0}Y
\]

is fully faithful on subobject posets. For a monomorphism \(U\hookrightarrow Y\), its only possible descent is

\[
\operatorname{im}(U\longrightarrow\tau_{\leq0}Y).
\]

The theorem does not by itself prove that the pullback of this candidate is \(U\). That essential-surjectivity assertion remains the missing part of \(\mathrm{TD}(-1)\).

## 1. A fixed finite homotopy type

Let \(K\) be the finite presentation complex

\[
K=\langle a,b\mid (ab)^2a^{-3},\ a^3b^{-5}\rangle.
\]

Its cellular chain complex has one zero-cell, two one-cells, and two two-cells. The boundary map in positive dimensions is

\[
\partial_2=
\begin{pmatrix}-1&3\\2&-5\end{pmatrix},
\qquad \det(\partial_2)=-1.
\]

Thus \(K\) is connected and has zero reduced integral homology. Its suspension is a simply connected acyclic CW complex. The Hurewicz and Whitehead theorems therefore give

\[
\Sigma K\simeq *.
\tag{1}
\]

Here and below, suspension is the homotopy pushout \(*\amalg_K*\).

Let

\[
C_a=K\amalg_{S^1}*
\]

be the homotopy cofiber of the loop \(a:S^1\to K\). This is obtained by attaching one two-cell killing \(a\). After setting \(a=1\), the original relations become \(b^2=1\) and \(b^5=1\), hence \(b=1\). Consequently \(C_a\) is simply connected. The relative homology sequence, or its three-column cellular boundary matrix, gives

\[
\widetilde H_i(C_a;\mathbb Z)=
\begin{cases}
\mathbb Z,&i=2,\\
0,&i\ne2.
\end{cases}
\]

Choose a map \(S^2\to C_a\) representing a generator of \(\pi_2(C_a)\cong H_2(C_a;\mathbb Z)\). It is a homology equivalence between simply connected CW complexes, and hence a homotopy equivalence. Therefore

\[
C_a\simeq S^2.
\tag{2}
\]

The canonical map

\[
i:K\longrightarrow C_a
\]

is nullhomotopic. To check this, use (2). For a two-dimensional CW complex, based homotopy classes of maps into \(S^2\) are classified by \(H^2(-;\mathbb Z)\); here that group is zero. Explicitly, homotope a map on the one-skeleton to the basepoint. Its two cell degrees form an element of \(\mathbb Z^2\); changing the two chosen edge nullhomotopies changes those degrees by \(\partial_2^t\). This matrix is invertible over \(\mathbb Z\), so both degrees can be made zero. The map is then nullhomotopic. In particular,

\[
i\simeq *.
\tag{3}
\]

There is also a finite group which separates \(a\) from the constant loop. The assignments

\[
a\longmapsto(1\ 3\ 5),\qquad
b\longmapsto(1\ 2\ 5\ 3\ 4)
\]

define a homomorphism \(\pi_1K\to A_5\). With right-to-left composition their product is \((1\ 2)(3\ 4)\), so both defining relations hold, while the image of \(a\) is nonidentity.

Equations (1)--(3) are assertions about particular finite CW complexes and maps. Write \(K_{\mathcal C}=K\otimes1_{\mathcal C}\). Tensoring with the terminal object transports the displayed finite homotopy types and maps to any infinity-category with finite colimits. This uses the actual homotopies and equivalences of these finite complexes, not an internal Whitehead principle for arbitrary objects of \(\mathcal C\).

The homotopy-theoretic facts used in this paragraph are the cellular homology calculation, the simply connected Hurewicz and Whitehead theorems, and the two-dimensional obstruction calculation. See Hatcher, [Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html), Chapters 2 and 4. All group and matrix calculations specific to \(K\) are displayed above.

## 2. Three finite categorical lemmas

Call an arrow \(f:X\to Y\) **acyclic in the codiagonal sense** if its codiagonal

\[
Y\amalg_XY\longrightarrow Y
\]

is an equivalence. This terminology will only be used with this explicit meaning.

By the pushout mapping property, this is equivalent to requiring

\[
\operatorname{Map}(Y,Z)\longrightarrow\operatorname{Map}(X,Z)
\]

to be a monomorphism of spaces for every \(Z\). This characterization shows that such arrows are stable under pushout. If colimits are universal, they are also stable under pullback.

**Lemma 1.** If an acyclic arrow \(f:X\to Y\) is nullhomotopic to a constant map at a chosen point of \(Y\), then \(Y\simeq1\).

Indeed, the identity of \(Y\) and its constant endomorphism have homotopic restrictions along \(f\). The displayed monomorphism of mapping spaces gives a homotopy between those two endomorphisms. The chosen point \(1\to Y\) and the terminal arrow \(Y\to1\) are consequently inverse equivalences.

**Lemma 2.** For every \(A\), the canonical inclusion

\[
k_A:K_{\mathcal C}\longrightarrow
J(A):=A*K_{\mathcal C}
=A\amalg_{A\times K_{\mathcal C}}K_{\mathcal C}
\]

is acyclic in the codiagonal sense.

By universality of finite colimits and (1),

\[
A\amalg_{A\times K_{\mathcal C}}A
\simeq A\times\Sigma K_{\mathcal C}
\simeq A.
\]

Thus \(A\times K_{\mathcal C}\to A\) is acyclic. Its pushout is \(k_A\), proving the lemma.

**Lemma 3.** For any map \(k:K_{\mathcal C}\to Z\), if its restriction to the loop \(a\) is nullhomotopic, then \(k\) is nullhomotopic.

The given nullhomotopy extends \(k\) across the pushout \((C_a)_{\mathcal C}=K_{\mathcal C}\amalg_{S^1_{\mathcal C}}1\). Equation (3) says that the canonical map from \(K_{\mathcal C}\) to that pushout is nullhomotopic. The resulting factorization proves the assertion.

All three lemmas apply in every slice of \(\mathcal C\). Finite colimits in a slice are van Kampen, and pullback carries the finite constant construction \(K_{\mathcal C}\) to \(K\otimes1\) in that slice.

## 3. The finite support formula is subterminal

Use the vertex of \(K\) to point \(J(A)\). The constant loop and the loop induced by \(a\) define two sections

\[
e,a_A:1\rightrightarrows\Omega J(A).
\]

Put

\[
P(A)=1\times_{\Omega J(A)}1,
\tag{4}
\]

where the two arrows are \(e\) and \(a_A\).

Work now in \(\mathcal C_{/P(A)}\). By the defining pullback (4), the loop \(a_A\) is nullhomotopic in this slice. Lemma 3 therefore makes

\[
(K_{\mathcal C})_{P(A)}\longrightarrow J(A)_{P(A)}
\]

nullhomotopic. Lemma 2 makes the same arrow acyclic. Lemma 1 then gives

\[
P(A)\times J(A)\simeq P(A)
\]

over \(P(A)\). Pulling (4) back to \(P(A)\), both sections now take values in the terminal loop object. Hence

\[
P(A)\times P(A)\longrightarrow P(A)
\]

is an equivalence. Its diagonal section is an equivalence as well. Thus \(P(A)\to1\) is a monomorphism.

This is the step that avoids any appeal to a general assertion that an acyclic, simply connected object of \(\mathcal C\) is contractible. Only Lemmas 1--3, which use the fixed finite complex, are applied.

## 4. The unit and the empty case

There is a map \(A\to P(A)\). To construct it, work over \(A\). The first factor in the join \(A_A*K_A\) has the diagonal as a section. Restricting the join cocone to that section contracts the inclusion \(K_A\to J(A)_A\) to a constant map. Lemmas 1 and 2 make \(J(A)_A\) terminal. Its two specified loops therefore agree, giving the required map to the pullback (4). Since \(P(A)\) is subterminal, the space of choices of this unit is contractible.

Next,

\[
P(0)\simeq0.
\tag{5}
\]

Interpret the finite \(A_5\)-set with its \(\pi_1K\)-action as a local system in \(\mathcal C\). Finite van Kampen descent along the finite cell construction of \(K\) supplies the corresponding arrow over \(K_{\mathcal C}\). Choosing the identity element of the fiber gives its transport map

\[
r:\Omega K_{\mathcal C}\longrightarrow
G:=\coprod_{g\in A_5}1.
\]

The images of the constant loop and \(a\) are distinct coproduct sections of \(G\). Finite coproducts are disjoint, so their pullback is \(0\). The pullback defining \(P(0)\) therefore maps to \(0\). The initial object is strict, as follows from van Kampen descent for the empty colimit, and (5) follows.

This local-system argument uses only the external finite action and finite descent. It does not assume that \(BA_5\), a universe, or an object classifier exists in \(\mathcal C\).

## 5. Closed reflection along a subterminal

For a subterminal \(S\hookrightarrow1\), define

\[
L_SX=X\amalg_{S\times X}S.
\]

This functor is left exact under finite van Kampen descent. Here are the needed details.

Universality gives \(S\times L_SX\simeq S\), and the pushout mapping property shows that \(L_S\) reflects onto those \(Z\) with \(S\times Z\simeq S\). Also \(L_S1\simeq1\). Expanding two universal pushouts gives

\[
\begin{aligned}
L_SX\times L_SY
&\simeq (X\times L_SY)\amalg_{S\times X}S\\
&\simeq
\bigl((X\times Y)\amalg_{S\times X\times Y}(S\times X)\bigr)
\amalg_{S\times X}S\\
&\simeq L_S(X\times Y).
\end{aligned}
\]

The calculation also holds in every slice.

For \(X\to Z\), set

\[
X'=X\amalg_{S\times X}(S\times Z)
\]

in \(\mathcal C_{/Z}\). Its restriction to \(S\times Z\) is terminal. Van Kampen descent along \(Z\leftarrow S\times Z\to S\) therefore gives

\[
L_SX\times_{L_SZ}Z\simeq X',\qquad
L_SX\times_{L_SZ}S\simeq S.
\]

For a cospan \(X\to Z\leftarrow Y\), the comparison

\[
L_S(X\times_ZY)\longrightarrow L_SX\times_{L_SZ}L_SY
\]

becomes an equivalence after pullback to \(S\). After pullback to \(Z\), it is the product comparison for the closed reflection in \(\mathcal C_{/Z}\), already proved above. Van Kampen descent makes those pullbacks jointly conservative. The comparison is therefore an equivalence, proving left exactness.

For subterminal \(S\), one has \(J(S)=L_SK_{\mathcal C}\). Since \(L_S\) preserves terminal objects, loop objects, and the specified pullback of points, equations (4) and (5) give

\[
P(S)\simeq L_SP(0)\simeq L_S0\simeq S.
\tag{6}
\]

## 6. The support universal property and stable images

If \(A\to S\) is a map to a subterminal, functoriality of (4) and (6) give

\[
P(A)\longrightarrow P(S)\simeq S.
\]

Conversely, a map \(P(A)\to S\) composes with the unit to give \(A\to S\). Both mapping spaces into \(S\) are propositions. Thus

\[
\operatorname{Map}(P(A),S)\simeq\operatorname{Map}(A,S).
\]

This proves that \(P(A)\) is the global subterminal reflection of \(A\).

Apply the same construction in \(\mathcal C_{/B}\) to an arrow \(f:E\to B\). It factors \(f\) as

\[
E\longrightarrow I_B(f)\lhook\joinrel\longrightarrow B.
\]

The arrow \(I_B(f)\hookrightarrow B\) is the least subobject of \(B\) through which \(f\) factors. The first arrow is left orthogonal to every monomorphism. Indeed, a lifting problem against a monomorphism can be pulled back over \(I_B(f)\); its total arrow to \(B\) is then a subobject of \(B\). The support universal property gives the lift, with a contractible space of choices.

Every step in (4), including \(J\), loops, and the two specified sections, uses finite limits and finite colimits. Since finite colimits are universal, pullback along \(B'\to B\) carries this construction in \(\mathcal C_{/B}\) to the same construction in \(\mathcal C_{/B'}\). The image factorizations therefore commute with arbitrary pullback. This proves the theorem.

Nothing in this proof identifies the image-factor left maps with effective epimorphisms. The latter property would require a separate argument concerning their Cech nerves.

## 7. Full faithfulness in \(\mathrm{TD}(-1)\)

Assume now that global zero-truncation exists, and put \(B=\tau_{\leq0}Y\). Its unit \(u:Y\to B\) is left orthogonal to every monomorphism. For a lifting problem, pull the right-hand monomorphism back to \(B\). Its total space is zero-truncated because its base \(B\) is zero-truncated. The global adjunction supplies the unique lift; the same adjunction on \(B\) verifies that the lift lies over \(B\).

The image-factor left class is stable under pullback by the theorem. Suppose subobjects \(M,N\hookrightarrow B\) satisfy

\[
u^*M\leq u^*N.
\]

The projection \(u^*M\to M\) belongs to that left class. Its composite to \(B\) factors through \(N\). Orthogonality against \(N\hookrightarrow B\) therefore gives \(M\to N\) over \(B\). Thus \(u^*\) reflects the subobject order, as well as preserving it:

\[
u^*:\operatorname{Sub}(B)\longrightarrow\operatorname{Sub}(Y)
\quad\text{is fully faithful.}
\]

For \(U\hookrightarrow Y\), put

\[
V=\operatorname{im}(U\longrightarrow B).
\]

There is a canonical monomorphism

\[
U\longrightarrow Y\times_B V.
\tag{7}
\]

If \(U\simeq u^*T\) for a subobject \(T\hookrightarrow B\), then \(U\to T\) is a pullback of \(u\), hence belongs to the image-factor left class. Consequently \(V=T\). Thus \(V\) is the only possible descent, and essential surjectivity is equivalent to (7) being an equivalence for every \(U\).

A sufficient next step would be to prove that

\[
\Delta_u:Y\longrightarrow Y\times_B Y
\]

belongs to the image-factor left class. Its image would then identify the diagonal-image relation on \(Y\) with the kernel relation of \(u\), and the relation-invariance of every subobject would make (7) an equivalence. The present proof does not establish this diagonal assertion.


---

## 8. Zero-truncation commutes with closed reflection

Let \(S\hookrightarrow1\) be a global subterminal, and retain the closed reflector

\[
L_S(X)=X\amalg_{S\times X}S
\]

from Section 5. There is a canonical equivalence

\[
\tau_{\le0}L_S(X)\simeq L_S(\tau_{\le0}X).
\tag{8}
\]

**Proof.** First suppose \(X\) is \(S\)-closed, meaning \(S\times X\simeq S\). Pull back its zero-truncation unit along \(S\times\tau_{\le0}X\to\tau_{\le0}X\). This gives

\[
S\simeq S\times X\longrightarrow S\times\tau_{\le0}X.
\]

The arrow has full image by the proved pullback stability of the image-factor left class. It is also a monomorphism: its source is subterminal and its target is zero-truncated, so every induced map of mapping spaces has empty or contractible fibers. An arrow in both classes of an orthogonal factorization system is an equivalence. Hence \(S\times\tau_{\le0}X\simeq S\), proving that zero-truncation preserves \(S\)-closed objects.

Section 5 proves that \(L_S\) is left exact, so it preserves zero-truncated objects. Both composites in (8) consequently take values in the full subcategory of zero-truncated, \(S\)-closed objects. For any object \(Z\) in that subcategory, the two reflection adjunctions identify maps from either composite to \(Z\) with maps from \(X\) to \(Z\). Both composites therefore give the reflector onto that intersection, proving (8). ∎

This proves commutation with these particular global closed reflections. It does not construct zero-truncation in an arbitrary slice. The same argument does not apply to positive truncation levels: a map from a subterminal to a higher truncated target need not be monic.

## Part III. Restricted positive results

## A. Complemented subobjects and represented classifiers

## 1. The intrinsic complemented-subobject theorem

**Proposition.** Let \(\mathcal C\) have finite limits and van Kampen finite colimits. Suppose every monomorphism in \(\mathcal C\) is complemented, and suppose the intrinsically \(0\)-truncated objects of \(\mathcal C\) form a reflective subcategory. Then for every \(Y\in\mathcal C\), pullback along its global truncation unit

\[
u:Y\longrightarrow B=\tau_{\leq0}^{\mathcal C}Y
\]

induces an equivalence of posets

\[
u^*:\operatorname{Sub}_{\mathcal C}(B)
\xrightarrow{\sim}\operatorname{Sub}_{\mathcal C}(Y).
\]

Thus \(\mathrm{TD}(-1)\) holds in \(\mathcal C\).

Here \(\operatorname{Sub}_{\mathcal C}(X)\) is the poset of monomorphisms to \(X\), up to equivalence, ordered by factorization. Its associated infinity-category is the category of \((-1)\)-truncated arrows to \(X\).

### Proof

The finite van Kampen hypothesis implies that finite coproducts are disjoint and universal. One way to read this implication is the equivalence

\[
\mathcal C_{/A\amalg B}\simeq\mathcal C_{/A}\times\mathcal C_{/B}.
\]

In particular, coproduct injections are monomorphisms, and products distribute over finite coproducts.

Set \(2=1\amalg1\) and fix the first summand \(t:1\hookrightarrow2\). The object \(2\) is intrinsically \(0\)-truncated. Indeed,

\[
2\times2\simeq1\amalg1\amalg1\amalg1,
\]

and its diagonal \(2\to2\times2\) is the inclusion of the two diagonal summands. It is a monomorphism, being a coproduct-summand inclusion. The diagonal criterion for truncation therefore makes \(2\) \(0\)-truncated.

Every monomorphism \(A\hookrightarrow X\) is, by hypothesis, the inclusion in a decomposition \(X\simeq A\amalg A^c\). Define \(\chi_A:X\to2\) to be the first summand map on \(A\) and the second on \(A^c\). Disjointness and universality make \(A\) the pullback of \(t\). Conversely, pulling any map \(X\to2\) back along the two summand inclusions gives a coproduct decomposition of \(X\).

The complement is unique as a subobject. If \(B\) and \(C\) both complement \(A\) in \(X\), pulling \(X\simeq A\amalg B\) back along \(C\to X\) gives

\[
C\simeq(C\times_X A)\amalg(C\times_X B)
 \simeq C\times_X B,
\]

so \(C\leq B\). Reversing \(B\) and \(C\) gives equality. Since the category of subobjects is a poset, the equivalence identifying the complements over \(X\) is unique up to contractible choice. The coproduct universal property then makes \(\chi_A\) unique. Thus the classification above is a natural bijection of sets

\[
\pi_0\operatorname{Map}_{\mathcal C}(X,2)
\cong\operatorname{Sub}_{\mathcal C}(X).
\]

The space \(\operatorname{Map}_{\mathcal C}(X,2)\) is discrete by the intrinsic calculation above. The global reflection adjunction therefore gives a bijection

\[
\operatorname{Map}_{\mathcal C}(B,2)
\xrightarrow{\sim}\operatorname{Map}_{\mathcal C}(Y,2).
\]

Naturality of the characteristic-map correspondence identifies this bijection with \(u^*\) on the underlying sets of subobjects. In particular, every subobject \(A\hookrightarrow Y\) descends explicitly: factor \(\chi_A\) through \(u\), obtaining \(\bar\chi_A:B\to2\), and take

\[
\bar A=B\times_{2,\bar\chi_A}1.
\]

Then \(u^*\bar A\simeq A\).

It remains to verify that the inverse bijection preserves the order. Pullback preserves finite intersections of subobjects. Suppose \(M,N\hookrightarrow B\) satisfy \(u^*M\leq u^*N\). Then

\[
u^*(M\cap N)
\simeq u^*M\cap u^*N
\simeq u^*M.
\]

Injectivity of \(u^*\) on subobject classes implies \(M\cap N\simeq M\), hence \(M\leq N\). Thus \(u^*\) reflects order as well as preserving it. Its bijection on subobject classes is an isomorphism of posets, proving the proposition. \(\square\)

### Corollary for a Boolean ambient infinity-topos

Let \(\mathcal E\) be a Boolean infinity-topos, and let \(\mathcal C\subseteq\mathcal E\) be a full subcategory closed under ambient finite limits and finite colimits. If global \(\tau_{\leq0}^{\mathcal C}\) exists, then \(\mathrm{TD}(-1)\) holds in \(\mathcal C\).

To check the intrinsic proposition's hypotheses, finite van Kampen descent restricts to \(\mathcal C\): a finite cartesian family in \(\mathcal C\) has its total-space colimit in \(\mathcal C\), and its ambient pullbacks give its descent. Monomorphisms in \(\mathcal C\) are precisely its ambient monomorphisms, since this is the finite-limit condition that the diagonal is invertible. For such a monomorphism \(A\hookrightarrow X\), its ambient Boolean characteristic map \(X\to2\) belongs to \(\mathcal C\) by fullness. The complement is its pullback along the other summand of \(2\), and therefore belongs to \(\mathcal C\) by finite-limit closure. Every monomorphism in \(\mathcal C\) is thus complemented, as required.

This corollary includes full finite-limit/finite-colimit closed subcategories of spaces and of \(\mathcal S/B\): a monomorphism of spaces is an inclusion of connected components, so its complement exists, also in every slice. It does not apply automatically to arrow categories \(\operatorname{Arr}(\mathcal E)\), which need not be Boolean even when \(\mathcal E\) is Boolean.

The intrinsic proposition uses the actual classifier \(2\), whose existence with the required classification property follows here from complementedness. It does not establish the original theorem without that additional hypothesis.

## 2. A finite univalent-classifier criterion

A global subobject classifier is stronger than necessary for this proof. The following finite condition suffices.

**Definition.** A monomorphism \(V\hookrightarrow Q\) is a univalent subobject family if, for every \(X\in\mathcal C\), its pullback map

\[
\operatorname{Map}_{\mathcal C}(X,Q)
\longrightarrow\operatorname{Sub}_{\mathcal C}(X)
\]

is injective on equivalence classes. When \(Q\) is \(0\)-truncated, its mapping spaces are discrete, so this is an ordinary injectivity assertion. It says that two maps to \(Q\) classify equivalent subobjects precisely when the maps are equal. The family is permitted to classify only some subobjects.

Assume the following condition:

> Every finite list of monomorphisms, whose codomains may differ, is classified by a common univalent subobject family \(V\hookrightarrow Q\) with \(Q\) intrinsically \(0\)-truncated.

This asks for a classifier for each finite list, with uniqueness of its classification maps. It neither asks for one classifier for every subobject at once nor asks for exponentials or universes.

**Proposition.** Let \(\mathcal C\) have finite limits and a global \(0\)-truncation reflector. If the finite univalent-classifier condition holds, then \(\mathrm{TD}(-1)\) holds.

### Proof

Let \(u:Y\to B=\tau_{\leq0}Y\).

For a subobject \(A\hookrightarrow Y\), choose a classifier \(V\hookrightarrow Q\) and a map \(\chi:Y\to Q\). Since \(Q\) is \(0\)-truncated, \(\chi\) factors uniquely through \(u\). Pulling \(V\) back along the resulting map \(B\to Q\) gives a subobject of \(B\) whose pullback is \(A\). This proves surjectivity on subobject classes.

For injectivity, suppose \(M,N\hookrightarrow B\) have equivalent pullbacks to \(Y\). Choose one univalent \(0\)-truncated family classifying both, with classification maps \(a,b:B\to Q\). The maps \(au\) and \(bu\) classify the two equivalent pullbacks. Univalence gives \(au=bu\). The reflection adjunction makes

\[
\operatorname{Map}_{\mathcal C}(B,Q)
\longrightarrow\operatorname{Map}_{\mathcal C}(Y,Q)
\]

a bijection, so \(a=b\), and consequently \(M\simeq N\).

Finally, pullback preserves meets; the same calculation as in §1 shows that injectivity on subobject classes implies order reflection. Hence \(u^*\) is an isomorphism of posets. \(\square\)

### What weaker classification gives

If each individual monomorphism is a pullback of some monomorphism \(V\to Q\) with \(Q\) \(0\)-truncated, but there is no uniqueness condition on classification maps, the same argument proves essential surjectivity of \(u^*\). That argument does not prove injectivity or order reflection: equivalent pullbacks need not give equal maps to a non-univalent classifier.

Under the original finite van Kampen hypotheses, Part II already proves full faithfulness independently of classification. In that setting, individual classification by some represented zero-truncated base is therefore sufficient for all of TD(−1); the additional univalence condition can be omitted.

The tautological family over the presheaf of all subobjects is univalent, but its base is a presheaf, not necessarily a represented \(0\)-truncated object of \(\mathcal C\). Passing from that presheaf-level classification to the finite represented classifiers required above is precisely an additional step; it is not supplied merely by finite van Kampen descent.

## Background references

- Jacob Lurie, *Higher Topos Theory*, §§5.5.6 and 6.1: intrinsic truncation, subobject classifiers, and universal/disjoint coproducts. [Author's PDF](https://people.math.harvard.edu/~lurie/papers/HTT.pdf).
- Peter T. Johnstone, *Sketches of an Elephant*, the definitions of Boolean topoi and complemented subobjects. The classification by \(2\) in the Boolean case is also proved directly above, so no additional theorem about truncation descent is being invoked.

The two descent propositions and their finite-classifier variants are proved in full above.


---

## B. Universal effective quotients of diagonal images

## Scope

The following criterion proves \(\mathrm{TD}(-1)\) from stable image factorizations and a restricted quotient hypothesis. The quotient hypothesis concerns only the image of the diagonal of each object; it does not require effective quotients of all groupoid objects.

Neither stable images nor the existence of global zero-truncation is asserted here to imply this quotient hypothesis. In particular, this criterion does not settle the original finite van Kampen problem.

## 1. Assumptions and statement

Let \(\mathcal C\) be an infinity-category with finite limits. Assume the following.

1. **Stable images.** Every arrow factors as

   \[
   A\overset{e}{\longrightarrow}\operatorname{im}(f)
   \overset{m}{\lhook\joinrel\longrightarrow}B,
   \]

   where \(m\) is a monomorphism and \(e\) belongs to the left orthogonal of the monomorphisms. These left maps are stable under pullback. Equivalently, the factorization system with monomorphisms as its right class exists and is stable under pullback.

2. **Universal effective quotients of diagonal images.** For every \(Y\), let

   \[
   R_Y\lhook\joinrel\longrightarrow Y\times Y
   \]

   be the image of \(\Delta_Y:Y\to Y\times Y\). The internal equivalence relation \(R_Y\) admits an augmented groupoid nerve

   \[
   (R_Y)_\bullet\longrightarrow Q_Y,
   \qquad q_Y:Y\longrightarrow Q_Y,
   \]

   such that:

   - the augmentation is a colimit diagram;
   - the canonical arrow \(R_Y\to Y\times_{Q_Y}Y\) is an equivalence;
   - after pullback along any \(T\to Q_Y\), the augmented diagram remains a colimit diagram.

Here “effective” means the second condition, and “universal” means the third condition. The first and second conditions identify the displayed groupoid nerve with the Cech nerve of \(q_Y\), with colimit \(Q_Y\). Consequently \(q_Y\) is an effective epimorphism. Effective epimorphy of the image-factor left maps is **not** included implicitly in assumption 1 and will not be used.

**Theorem.** Under these two assumptions, \(Q_Y\) is the global zero-truncation of \(Y\), and pullback induces an equivalence of subobject posets

\[
\operatorname{Sub}(Q_Y)\overset{\sim}{\longrightarrow}
\operatorname{Sub}(Y).
\]

Thus global zero-truncation exists, and \(\mathrm{TD}(-1)\) holds. If a global reflector \(\tau_{\leq0}\) was already specified, its universal property identifies \(q_Y\) with its unit, up to the unique equivalence of reflections.

No other finite colimits are required for this criterion.

## 2. The diagonal image is an equivalence relation

Write \(R=R_Y\), with projections \(r_0,r_1:R\rightrightarrows Y\), and write \(e:Y\to R\) for the image-factor left map of \(\Delta_Y\).

Reflexivity is supplied by \(e\). The coordinate interchange on \(Y\times Y\) preserves the image of the diagonal, and therefore gives symmetry.

For transitivity, put \(T=R\times_{Y}R\), where the pullback identifies the second endpoint of the first relation with the first endpoint of the second. The arrow

\[
Y\longrightarrow T
\]

which selects two identity relations is a composite of two pullbacks of \(e\), and hence belongs to the image-factor left class. The outer-endpoint arrow \(T\to Y\times Y\) restricts on this \(Y\) to \(\Delta_Y\), which factors through the monomorphism \(R\hookrightarrow Y\times Y\). Orthogonality therefore gives a factorization

\[
T\longrightarrow R\longrightarrow Y\times Y.
\]

Its space of choices is contractible because the last arrow is a monomorphism. The same uniqueness provides the associativity, unit, and inverse compatibilities. Thus \(R\hookrightarrow Y\times Y\) is an internal equivalence relation; its nerve is formed degreewise using finite pullbacks.

## 3. Universal effective epimorphisms detect truncation

Let \(q:Y\to Q\) be one of the quotients in assumption 2. Pullback

\[
q^*:\mathcal C_{/Q}\longrightarrow\mathcal C_{/Y}
\]

is conservative. Indeed, if an arrow over \(Q\) becomes an equivalence over \(Y\), its pullbacks to every degree of the Cech nerve are equivalences. Universality identifies the two original arrows with the respective colimits of those pullback diagrams. The original arrow is therefore an equivalence.

The same argument applies to every base change of \(q\). Since pullback also preserves finite limits, it detects monomorphisms: apply conservativity to the diagonal of the arrow being tested. More generally, the recursive diagonal characterization gives detection of each finite truncation level.

The two successive pullbacks along

\[
Y\times Q\longrightarrow Q\times Q,
\qquad
Y\times Y\longrightarrow Y\times Q
\]

are base changes of \(q\), so their composite detects monomorphisms. The pullback of \(\Delta_Q\) along this composite is

\[
Y\times_QY\longrightarrow Y\times Y.
\]

By effectiveness this arrow is \(R_Y\hookrightarrow Y\times Y\), which is a monomorphism. Hence \(\Delta_Q\) is a monomorphism, and \(Q\) is zero-truncated.

This argument does not assume, or need to prove separately, closure of universal effective epimorphisms under composition.

## 4. The quotient has the global truncation universal property

Let \(Z\) be zero-truncated, and let \(f:Y\to Z\). The composite

\[
Y\overset{\Delta_Y}{\longrightarrow}Y\times Y
\overset{f\times f}{\longrightarrow}Z\times Z
\]

factors through the monomorphism \(\Delta_Z:Z\hookrightarrow Z\times Z\). The universal property of the image then gives a factorization

\[
R_Y\longrightarrow Z\longrightarrow Z\times Z.
\]

Equivalently, \(fr_0\) and \(fr_1\) agree. All the mapping spaces into \(Z\) are discrete, so this agreement extends uniquely to a compatible map from the groupoid nerve \((R_Y)_\bullet\) to \(Z\). In detail, the limit of a cosimplicial diagram of discrete spaces is the equalizer of its degree-zero pair of coface arrows; higher compatibility is forced by the simplicial identities.

Since \(Q_Y\) is the colimit of that nerve,

\[
\operatorname{Map}(Q_Y,Z)
\simeq
\lim_{[k]\in\Delta}\operatorname{Map}((R_Y)_k,Z)
\simeq
\operatorname{Map}(Y,Z).
\]

Together with the preceding zero-truncation of \(Q_Y\), this proves its claimed universal property.

## 5. Every subobject is invariant under the diagonal-image relation

Fix a monomorphism \(s:S\hookrightarrow Y\). Pull back the image factorization of \(\Delta_Y\) along \(s\times\mathrm{id}_Y:S\times Y\to Y\times Y\). Stability of images identifies the resulting monomorphism with the image of the graph

\[
\Gamma_s:S\longrightarrow S\times Y.
\]

This graph factors as

\[
S\overset{\Delta_S}{\longrightarrow}S\times S
\overset{\mathrm{id}_S\times s}{\lhook\joinrel\longrightarrow}S\times Y.
\]

The second arrow is a monomorphism. Therefore the image of the graph factors through \(S\times S\). Equivalently, the second-endpoint arrow

\[
S\times_{Y,r_0}R_Y\longrightarrow Y
\]

factors through \(S\hookrightarrow Y\). This is the required relation-invariance of \(S\).

The resulting arrow \(S\times_{Y,r_0}R_Y\to S\) has a section, obtained from the identity relation of each point of \(S\). Its image in \(S\) is consequently all of \(S\).

## 6. Descent by taking an image in the quotient

Define

\[
\overline S=\operatorname{im}(S\longrightarrow Y\overset{q_Y}{\longrightarrow}Q_Y).
\]

By stability of images,

\[
Y\times_{Q_Y}\overline S
=\operatorname{im}(S\times_{Q_Y}Y\longrightarrow Y)
\]

as subobjects of \(Y\). Effectiveness identifies

\[
S\times_{Q_Y}Y\simeq S\times_{Y,r_0}R_Y.
\]

Section 5 identifies the image of the latter arrow to \(Y\) with precisely \(S\). Hence

\[
Y\times_{Q_Y}\overline S\simeq S.
\]

This proves surjectivity on subobjects.

For completeness, \(q_Y\) belongs to the left orthogonal of the monomorphisms. If its map to \(Q_Y\) factors through a subobject, the same factorization exists coherently on its entire Cech nerve, since that subobject is monic. The quotient colimit then factors through it as well; the subobject must be all of \(Q_Y\). Applying the same argument after an arbitrary square against a monomorphism proves the full orthogonality statement. By assumption 1, this left class is stable under pullback.

Suppose \(M,N\hookrightarrow Q_Y\) satisfy

\[
q_Y^*M\leq q_Y^*N.
\]

The arrow \(q_Y^*M\to M\) is a pullback of \(q_Y\), hence belongs to the left class. Its composite to \(Q_Y\) factors through \(N\). Orthogonality against \(N\hookrightarrow Q_Y\) therefore gives \(M\to N\) over \(Q_Y\). Thus pullback reflects the subobject order. It also preserves the order, so, together with surjectivity, it is an equivalence of posets.

This is \(\mathrm{TD}(-1)\).

## 7. What is still missing under finite van Kampen hypotheses alone

Stable images make \(R_Y=\operatorname{im}(\Delta_Y)\) available and prove that it is an equivalence relation. A global reflector \(Y\to\tau_{\leq0}Y\) has the same mapping property against global zero-types that the desired quotient would have. Neither fact by itself proves the decisive comparison

\[
R_Y\longrightarrow Y\times_{\tau_{\leq0}Y}Y
\]

to be an equivalence, or supplies the universal quotient cocone.

Taking a finite coequalizer or a finite groupoid skeleton and then applying global zero-truncation recovers the mapping property against zero-types. It does not, without another argument, establish the kernel-pair comparison or the universality required in assumption 2. Those are precisely the extra conclusions this criterion assumes.

All claims above are proved directly from the displayed assumptions. The terminology “effective epimorphism,” the recursive diagonal criterion for truncation, and Cech-nerve quotients agree with the conventions in Lurie's [Higher Topos Theory](https://people.math.harvard.edu/~lurie/papers/HTT.pdf), Sections 5.5.6 and 6.2.3. No theorem about effectivity in infinity-topoi is being imported into the weaker hypotheses.


---

## Part IV. Counterexamples to proposed proof strategies

## A. Truncated finite-continuous presheaves

## Status and purpose

The construction below is a counterexample to an auxiliary representability claim, not a counterexample to truncation descent itself. It proves that finite-colimit continuity and truncated values do **not** force a presheaf to factor through the corresponding global truncation reflector, even when the source has finite limits, van Kampen finite colimits, and all global truncation reflectors.

It also proves that the filtered-colimit extension of an intrinsic truncation reflector need not be the intrinsic truncation reflector on an Ind-completion. A second construction gives a univalent family of double covers whose base is finite-continuous and has a representable diagonal, yet does not respect global \(1\)-truncation. Both constructions are obstructions to proposed proof methods. Neither is a counterexample to the original statement about the full class of all truncated arrows.

## 1. The source category

Let \(\mathcal C\) be the full subcategory of spaces admitting a countable simplicial-set model. Choose an essentially small skeleton. A simplicial set is called countable here when the disjoint union of its sets of simplices over all simplicial degrees is countable.

This category has the following properties.

1. It has finite limits and finite colimits, computed in spaces. Finite products and finite homotopy-limit constructions preserve countability. Finite homotopy-colimit constructions preserve countability as well: the simplicial replacement of a finite diagram of countable models is countable, and a countable Kan replacement can be obtained by attaching countably many horns through countably many stages.
2. Its finite colimits are van Kampen. For a finite diagram in \(\mathcal C\), the comparison from its slice over the colimit to the limit of the slices is fully faithful because the same comparison is an equivalence in spaces. A cartesian family of arrows in \(\mathcal C\) has a finite colimit of its total spaces in \(\mathcal C\); van Kampen descent in spaces identifies its pullbacks with the given family. This proves essential surjectivity in \(\mathcal C\).
3. It has all global truncation reflectors, given by the ordinary truncations of spaces. These preserve countability. For example, for a countable Kan complex one may use a suitable finite coskeleton as a model of its Postnikov truncation; each simplicial degree of that coskeleton is specified by finitely many simplices of the original complex. The adjunction in spaces restricts to the full subcategory.
4. It contains \(*\), \(B\mathbf Z/2\), and \(K(\mathbf F_2,d)\) for every positive integer \(d\). The nerve of \(\mathbf Z/2\) is countable. Dold–Kan models for \(K(\mathbf F_2,d)\) are finite in each simplicial degree and hence countable.

Intrinsic truncation in \(\mathcal C\) agrees with truncation as a space. Necessity follows by testing against \(*\); sufficiency follows because a mapping space into an \(n\)-truncated space is \(n\)-truncated.

The countability restriction is only a convenient size convention. The same presheaf can be considered on all spaces after enlarging universes.

## 2. The square telescope

Write \(K_d=K(\mathbf F_2,d)\), and let \(u_d\in H^d(K_d;\mathbf F_2)\) be its universal class. Choose a map

\[
q_d:K_d\longrightarrow K_{2d}
\]

representing \(u_d^2\). Consequently, for every space \(X\), postcomposition with \(q_d\) sends a cohomology class \(a\in H^d(X;\mathbf F_2)\) to \(a^2\in H^{2d}(X;\mathbf F_2)\).

Let \(y:\mathcal C\to\mathcal P(\mathcal C)\) denote the Yoneda embedding. Define

\[
P=\operatorname*{colim}_{i\geq0} yK_{2^i},
\]

where the transition from stage \(i\) to stage \(i+1\) is induced by \(q_{2^i}\). This is a filtered colimit in the presheaf category, so explicitly

\[
P(X)=\operatorname*{colim}_{i\geq0}
       \operatorname{Map}(X,K_{2^i}).
\]

In particular, \(P\in\operatorname{Ind}(\mathcal C)\).

## 3. Higher homotopies vanish at every component

Fix \(d>0\), a space \(X\), a point \(a\) of \(\operatorname{Map}(X,K_d)\), and \(k\geq1\). The point \(a\) determines a cohomology class, also denoted \(a\), in \(H^d(X;\mathbf F_2)\).

A based \(k\)-sphere in the mapping space is represented by a map

\[
X\times S^k\longrightarrow K_d
\]

whose restriction to \(X\times\{*\}\) is \(a\). Using the splitting for the cohomology of a product with a sphere, its class has the form

\[
\beta=p_X^*a+p_X^*b\smile p_S^*v,
\qquad b\in H^{d-k}(X;\mathbf F_2),
\]

where \(v\) generates \(H^k(S^k;\mathbf F_2)\), and \(b=0\) when \(d-k<0\). This is the usual identification

\[
\pi_k\operatorname{Map}(X,K_d)_a\cong H^{d-k}(X;\mathbf F_2).
\]

After postcomposition with \(q_d\), the class becomes

\[
\beta^2=(p_X^*a)^2
       +2p_X^*a\smile p_X^*b\smile p_S^*v
       +(p_X^*b\smile p_S^*v)^2
       =p_X^*(a^2).
\]

The middle term vanishes in characteristic two; the last term vanishes because \(v^2=0\) for \(k>0\). Thus its reduced sphere coefficient is zero. Equivalently, the corresponding class relative to \(X\times\{*\}\) vanishes. There is no relative-cohomology ambiguity: restriction to \(X\times\{*\}\) has a section induced by the projection to \(X\), so the relevant relative cohomology embeds as the kernel of restriction.

Therefore

\[
(q_d)_*:\pi_k\operatorname{Map}(X,K_d)_a
  \longrightarrow
  \pi_k\operatorname{Map}(X,K_{2d})_{a^2}
\]

is the zero homomorphism for every \(k>0\) and **every** \(a\), including nonzero components.

One can also express this calculation using Steenrod squares. The operation \(a\mapsto a^2\) on degree \(d\) is \(\operatorname{Sq}^d\); its action on \(\pi_k\) is \(\operatorname{Sq}^d\) on \(H^{d-k}(X;\mathbf F_2)\), which vanishes by instability when \(k>0\). The direct calculation above avoids needing this alternative description.

Homotopy groups commute with filtered colimits of spaces. Every point of \(P(X)\) is represented at some stage, and every positive homotopy group based there is killed at the next stage. Hence

\[
\pi_k(P(X),p)=0\qquad(k>0)
\]

for every point \(p\). Consequently \(P(X)\) is a \(0\)-truncated space for every \(X\). In particular, \(P\) is a \(0\)-truncated presheaf and an intrinsically \(0\)-truncated object of \(\operatorname{Ind}(\mathcal C)\).

Its values may therefore be calculated as sets:

\[
P(X)\cong
\operatorname*{colim}_{i\geq0}
\bigl(H^{2^i}(X;\mathbf F_2),\ a\mapsto a^2\bigr).
\]

## 4. Finite-colimit continuity

Let \(D:K\to\mathcal C\) be a finite diagram. Each representable presheaf takes its colimit to a limit, and filtered colimits of spaces commute with finite limits. Therefore

\[
\begin{aligned}
P(\operatorname*{colim}_K D)
&\simeq \operatorname*{colim}_i
       \operatorname*{lim}_{k\in K^{\mathrm{op}}}
       \operatorname{Map}(D(k),K_{2^i})\\
&\simeq \operatorname*{lim}_{k\in K^{\mathrm{op}}}
       \operatorname*{colim}_i
       \operatorname{Map}(D(k),K_{2^i})\\
&\simeq \operatorname*{lim}_{k\in K^{\mathrm{op}}}P(D(k)).
\end{aligned}
\]

Thus \(P:\mathcal C^{\mathrm{op}}\to\mathcal S_{\leq0}\) takes finite colimits to finite limits.

## 5. The two decisive values

All positive-degree cohomology of a point vanishes, so

\[
P(*)\simeq *.
\]

On the other hand,

\[
H^*(B\mathbf Z/2;\mathbf F_2)\cong\mathbf F_2[x],
\qquad |x|=1.
\]

At stage \(i\), the degree \(2^i\) group has two elements, \(0\) and \(x^{2^i}\). Squaring sends them respectively to \(0\) and \(x^{2^{i+1}}\). Hence

\[
P(B\mathbf Z/2)\cong\{0,1\}.
\]

Since \(\tau_{\leq0}(B\mathbf Z/2)=*\), the map induced by the global truncation unit is

\[
P(*)\longrightarrow P(B\mathbf Z/2),
\]

the inclusion of the zero element into a two-element set. It is not an equivalence.

This proves that a \(0\)-truncated finite-colimit-continuous presheaf need not respect the global \(0\)-truncation reflector.

## 6. Consequences for Ind-completion

The inclusion \(\mathcal C_{\leq0}\hookrightarrow\mathcal C\) induces a fully faithful functor

\[
\operatorname{Ind}(\mathcal C_{\leq0})
\longrightarrow\operatorname{Ind}(\mathcal C).
\]

Every presheaf \(Q\) in its essential image is a filtered colimit of representables of discrete spaces. For a connected \(X\in\mathcal C\), each discrete space \(S\) satisfies

\[
\operatorname{Map}(X,S)\simeq S\simeq\operatorname{Map}(*,S).
\]

Taking the filtered colimit yields \(Q(X)\simeq Q(*)\). The values calculated above show that \(P\) does not have this property. Therefore

\[
P\in\operatorname{Ind}(\mathcal C)_{\leq0}
\quad\text{but}\quad
P\notin\operatorname{Ind}(\mathcal C_{\leq0}).
\]

In particular,

\[
\operatorname{Ind}(\mathcal C_{\leq0})
\ne\operatorname{Ind}(\mathcal C)_{\leq0}.
\]

The filtered-colimit extension of \(\tau_{\leq0}^{\mathcal C}\) sends \(P\) to \(*\), because every \(K_{2^i}\) is connected. Intrinsic \(0\)-truncation on \(\operatorname{Ind}(\mathcal C)\), which exists by presentability, fixes \(P\). Thus the filtered-colimit extension of the reflector is not the intrinsic truncation reflector on the Ind-completion.

This is an obstruction to a proposed proof method. It does not contradict truncation descent in \(\mathcal C\), since \(\mathcal C\) is a full subcategory of spaces and has the ordinary truncations.

## 7. The extra structure of the presheaf of truncated families

Now let \(\mathcal D\) be any essentially small category satisfying the finite-limit and finite-van-Kampen hypotheses in the original problem. Fix \(n\geq-1\). Define

\[
F_n(X)=(\mathcal D_{/X}^{\leq n})^\simeq,
\]

the maximal subgroupoid of the category of \(n\)-truncated arrows to \(X\). Let \(G_n(X)\) be the groupoid of pairs

\[
(p:E\to X,\ s:X\to E),
\qquad p\text{ is }n\text{-truncated},\quad p\circ s\simeq\operatorname{id}_X.
\]

There is a natural map \(G_n\to F_n\) forgetting the section.

### 7.1 Truncated values

Mapping spaces in \(\mathcal D_{/X}^{\leq n}\) are \(n\)-truncated: a mapping space from \(E\to X\) to an \(n\)-truncated \(E'\to X\) is a fiber of \(\operatorname{Map}(E,E')\to\operatorname{Map}(E,X)\), which is \(n\)-truncated by the definition of an \(n\)-truncated arrow. The equivalences form a union of connected components of that mapping space. Consequently the core \(F_n(X)\) is \((n+1)\)-truncated.

The fiber of \(G_n(X)\to F_n(X)\) at \(p\) is the section space \(\operatorname{Map}_{/X}(X,E)\), which is \(n\)-truncated. Since the base is \((n+1)\)-truncated, the total space \(G_n(X)\) is \((n+1)\)-truncated as well.

### 7.2 Finite-colimit continuity

Finite van Kampen descent identifies a slice over a finite colimit with the limit of the slices. Under this identification an arrow is \(n\)-truncated exactly when all its restrictions are \(n\)-truncated: the forward implication follows from pullback stability, and the reverse implication follows by computing mapping spaces into the arrow as limits of \(n\)-truncated mapping spaces.

Therefore \(F_n\) takes finite colimits to limits. The same is true of \(G_n\): the terminal arrow in each slice is compatible with the descent equivalence, and taking the groupoid of its arrows into the family commutes with this limit. Equivalently, both the family and its section descend under the slice equivalence.

### 7.3 Relative representability of the universal family

Let \(yX\to F_n\) correspond to an \(n\)-truncated arrow \(p:E\to X\). There is a cartesian square of presheaves

\[
\begin{array}{ccc}
yE&\longrightarrow&G_n\\
\downarrow&&\downarrow\\
yX&\longrightarrow&F_n.
\end{array}
\]

Indeed, evaluating its pullback on \(T\) gives a map \(f:T\to X\) together with a section of \(f^*E\to T\). This is precisely a map \(T\to E\) together with its composite to \(X\). Hence \(G_n\to F_n\) is relatively representable, and every one of its representable pullbacks is an \(n\)-truncated arrow in \(\mathcal D\).

The tautological family also has a classification property: paths between two points of \(F_n(X)\) are exactly equivalences between the corresponding arrows over \(X\). In particular, two distinct points of the set \(F_{-1}(X)\) cannot classify isomorphic subobjects. This is the relevant univalence property of the tautological family.

The square-telescope example supplies no counterexample to truncation descent for the particular presheaf \(F_n\). Sections 8–9 separate the additional properties of that presheaf: relative representability alone is insufficient, and even adding univalence and a representable diagonal is insufficient for an arbitrary selected class of truncated arrows.

## 8. Relative representability alone is still insufficient

Continue with the category \(\mathcal C\) and the exotic presheaf \(P\) of §§1–6. Let \(0\) denote the empty space. Since \(P(0)=*\), Yoneda gives a unique map

\[
y0\longrightarrow P.
\]

Both \(y0\) and \(P\) are \(0\)-truncated finite-colimit-continuous presheaves. Moreover, this map is a relatively representable monomorphism. For every map \(yX\to P\),

\[
yX\times_P y0\simeq y0.
\]

To check this equality, evaluate on a space \(T\in\mathcal C\). If \(T\ne0\), then \(\operatorname{Map}(T,0)=\varnothing\), so both sides are empty. If \(T=0\), then \(\operatorname{Map}(0,X)=*\) and \(P(0)=*\), so both sides are contractible. The representable pullback is therefore precisely the initial monomorphism \(0\to X\).

Nevertheless, its base \(P\) does not respect \(\tau_{\leq0}\). Thus the hypotheses

- finite-colimit continuity of the base and total presheaves;
- \(0\)-truncated values of both presheaves; and
- relative representability by monomorphisms

are insufficient by themselves.

This example does not have the tautological family's classification property. Every point of \(P(X)\) classifies the same initial subobject of \(X\), so at \(X=B\mathbf Z/2\) the two distinct points classify isomorphic subobjects. It is therefore not a univalent family.

A possible positive argument for the original problem must use more than relative representability. The next example shows that adding univalence and a representable diagonal still does not suffice for an arbitrary selected class of truncated families.

## 9. A univalent family with representable diagonal that still fails truncation locality

Continue to take \(\mathcal C\) to be the countable spaces, and set

\[
K=B(\mathbf Z/2)=K(\mathbf F_2,1)\simeq\mathbf{RP}^{\infty}.
\]

Let \(c\in H^1(K;\mathbf F_2)\) be its universal class. The first stage of the square telescope gives a map \(yK\to P\). There is also a zero section \(y*\to P\). Define the presheaf

\[
F=yK\times_P y*.
\]

### 9.1 Exact description of the selected families

Since \(P(X)\) is discrete, the map \(F(X)\to\operatorname{Map}(X,K)\) is the inclusion of a union of connected components. Its selected components are precisely the maps \(f:X\to K\) for which

\[
f^*c\in H^1(X;\mathbf F_2)
\]

is nilpotent. Indeed, the image of \(f^*c\) in the square telescope is zero exactly when one of its iterated squares is zero. This is equivalent to ordinary nilpotence, because any nilpotence exponent is bounded above by a power of two.

The usual equivalence \(K\simeq B\Sigma_2\) identifies \(\operatorname{Map}(X,K)\) with the groupoid of double covers of \(X\), with equivalences over \(X\) as paths. Thus \(F(X)\) is the full subgroupoid of double covers whose characteristic class is nilpotent. Every trivial double cover is selected.

### 9.2 Truncation, finite continuity, and Ind-membership

The presheaf \(yK\) is \(1\)-truncated, and \(F\to yK\) is a monomorphism. Hence \(F\) is \(1\)-truncated.

The three presheaves \(yK\), \(P\), and \(y*\) take finite colimits to limits. This property is closed under limits of presheaves, so \(F\) has the same finite-colimit-continuity property. This argument also proves the finite gluing assertion for nilpotent classes without requiring a separate Mayer–Vietoris proof.

Moreover, \(F\in\operatorname{Ind}(\mathcal C)\). An explicit presentation is

\[
F\simeq\operatorname*{colim}_{i\geq0}
y\bigl(K\times_{K(\mathbf F_2,2^i)}*\bigr),
\]

where \(K\to K(\mathbf F_2,2^i)\) represents \(c^{2^i}\). To verify the presentation, pull the filtered presentation of \(P\) back along the fixed map \(yK\), use the compatible zero sections, and commute the filtered colimit with the resulting finite limits. All displayed homotopy fibers are countable spaces.

### 9.3 The diagonal is relatively representable

For any maps \(yA\to F\) and \(yB\to F\), the fact that \(F\to yK\) is a monomorphism gives

\[
yA\times_F yB
\simeq yA\times_{yK}yB
\simeq y(A\times_K B).
\]

The last space belongs to \(\mathcal C\), by finite-limit closure. Thus the diagonal \(F\to F\times F\) is relatively representable.

### 9.4 The universal family is represented, relatively representable, and univalent

The universal double cover is \(*\to K\); its homotopy fiber is the two-element set \(\mathbf Z/2\). Its basepoint class has zero characteristic class, so its map \(y*\to yK\) factors through \(F\). Since \(F\to yK\) is a monomorphism, the total presheaf of the restricted universal family is still \(y*\):

\[
F\times_{yK}y*\simeq y*.
\]

Consequently there is a family

\[
y*\longrightarrow F
\]

whose total presheaf is representable, terminal, and finite-colimit-continuous. Pulling it back along a map \(yX\to F\), classified by \(f:X\to K\), gives

\[
yX\times_F y*\simeq y(X\times_K*).
\]

This is the represented double cover of \(X\). In particular, the family is relatively representable by \(0\)-truncated arrows.

The family is univalent. For any two selected double covers over \(X\), their equivalence space is their path space in \(\operatorname{Map}(X,B\Sigma_2)\). Since \(F(X)\) is a full union of connected components of that mapping space, this is also their path space in \(F(X)\). Hence the presheaf classifies its selected double covers without adding or discarding equivalences between them.

### 9.5 The three requested values

For a connected space \(X\), the mapping space \(\operatorname{Map}(X,K(\mathbf F_2,1))\) has

\[
\pi_0=H^1(X;\mathbf F_2),\qquad
\pi_1=H^0(X;\mathbf F_2)=\mathbf F_2,
\]

and no higher homotopy groups. Its component of the trivial map is canonically equivalent to \(K\), through the constant maps.

At a point the only degree-one class is zero, so

\[
F(*)\simeq K.
\]

For \(\mathbf{RP}^{\infty}\),

\[
H^*(\mathbf{RP}^{\infty};\mathbf F_2)=\mathbf F_2[c].
\]

Its zero degree-one class is nilpotent and its nonzero degree-one class is not. Thus only the trivial-double-cover component is selected:

\[
F(\mathbf{RP}^{\infty})\simeq K.
\]

For \(\mathbf{RP}^{2}\),

\[
H^*(\mathbf{RP}^{2};\mathbf F_2)
\cong\mathbf F_2[a]/(a^3).
\]

Both degree-one classes are nilpotent. Both double-cover components are therefore selected:

\[
F(\mathbf{RP}^{2})
\simeq K\amalg K.
\]

The two components classify the trivial double cover and the antipodal double cover \(S^2\to\mathbf{RP}^2\).

### 9.6 Failure of global \(1\)-truncation locality

The standard map

\[
i:\mathbf{RP}^2\longrightarrow\mathbf{RP}^{\infty}
\]

is the global \(1\)-truncation unit, up to its canonical identification: the universal cover of \(\mathbf{RP}^2\) is the simply connected sphere \(S^2\), so its fundamental group is \(\mathbf Z/2\), while \(\mathbf{RP}^{\infty}=B(\mathbf Z/2)\) is a \(1\)-type. The map induces the isomorphism on fundamental groups.

Nevertheless,

\[
F(i):F(\mathbf{RP}^{\infty})\longrightarrow F(\mathbf{RP}^2)
\]

is the inclusion of the trivial-cover component \(K\hookrightarrow K\amalg K\). It is not an equivalence. Therefore \(F\notin\operatorname{Ind}(\mathcal C_{\leq1})\): every filtered colimit of representables of \(1\)-truncated spaces respects the global \(1\)-truncation unit, whereas \(F\) does not.

This disproves the auxiliary claim that an \(m\)-truncated ind-object with relatively representable diagonal must belong to \(\operatorname{Ind}(\mathcal C_{\leq m})\). It also disproves the claim that finite-colimit continuity, a representable diagonal, and a univalent relatively representable family with \((n+1)\)-truncated base and total presheaves imply locality under \(\tau_{\leq n+1}\): here \(n=0\).

### 9.7 Why this is not a counterexample to the original truncation-descent statement

The presheaf \(F\) classifies a selected proper class of double covers, not all \(0\)-truncated arrows of \(\mathcal C\). The arrow

\[
*\longrightarrow\mathbf{RP}^{\infty}
\]

belongs to \(\mathcal C\), is \(0\)-truncated, and descends the antipodal double cover \(S^2\to\mathbf{RP}^2\). The nilpotence condition excludes that arrow from \(F(\mathbf{RP}^{\infty})\).

Indeed, in this example the canonical truncation candidate works exactly:

\[
\tau_{\leq1}(S^2)\longrightarrow\tau_{\leq1}(\mathbf{RP}^2)
\quad=\quad
*\longrightarrow\mathbf{RP}^{\infty},
\]

and its pullback is \(S^2\to\mathbf{RP}^2\). The example therefore isolates a failure of the proposed abstract-presheaf proof strategy. A positive proof for the original problem must use that its family presheaf classifies **every** \(n\)-truncated arrow, rather than only the finite-continuity, truncation, relative-representability, or univalence properties verified here.

## References for the background facts

- Jacob Lurie, *Higher Topos Theory*, Proposition 5.3.3.3: filtered colimits of spaces commute with finite limits. The same fact gives commutation with based iterated loop spaces; applying \(\pi_0\) gives commutation of positive homotopy groups with filtered colimits. Proposition 5.5.6.18 supplies truncation reflectors in presentable categories. [Author's PDF](https://people.math.harvard.edu/~lurie/papers/HTT.pdf).
- Allen Hatcher, *Algebraic Topology*, §3.2, for \(H^*(\mathbf{RP}^{\infty};\mathbf F_2)=\mathbf F_2[x]\) and \(H^*(\mathbf{RP}^{2};\mathbf F_2)=\mathbf F_2[x]/(x^3)\), and the cross-product/Künneth discussion for products with spheres. The projective-space calculation is Theorem 3.19 in the published book and Theorem 3.17 in the revised chapter PDF. [Author's §3.2 PDF](https://pi.math.cornell.edu/~hatcher/AT/ATch3.2.pdf).
- Allen Hatcher, *Algebraic Topology*, §4.3, for representability of ordinary cohomology by Eilenberg–Mac Lane spaces. [Author's book page](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html).

All claims specific to the square telescope and the nilpotent double-cover family, including the calculation at every component of the square telescope, are proved above.


---

## B. The proposed arrow closure is the entire arrow category

The fixed complex and its two loops are those proved in Part II. The following theorem rules out the entire proposed arrow-category construction.

## 2. Joining with this complex contracts every inhabited space

If \(A\) is a nonempty space, choose a point of \(A\). There are pointed equivalences

\[
A*K\simeq\Sigma(A\wedge K)
\simeq A\wedge\Sigma K\simeq *.
\]

The join and smash calculation is also recorded as Lemmas 2.22 and 2.23 in *Epimorphisms and Acyclic Types in Univalent Foundations*: https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/epimorphisms-and-acyclic-types-in-univalent-foundations/FA957B9E10172AD18D3271DA28980C45. Its acyclicity hypothesis is contractibility of the suspension, which was verified for \(K\) in Part II, §1.

Now let \(\mathcal E\) be an infinity-topos and let \(T\to1\) be an effective epimorphism. Write \(K_{\mathcal E}\) for the constant value of \(K\). Then

\[
T*K_{\mathcal E}\simeq1.
\]

To prove this without assuming enough points, pull back along the effective epimorphism \(T\to1\). In \(\mathcal E_{/T}\), the pullback of \(T\) has the diagonal as a chosen section. The pointed calculation above therefore contracts its join with the constant \(K\). Pullback along an effective epimorphism is conservative, so the original join is terminal as well. All join constructions commute with this pullback because colimits in an infinity-topos are universal.

## 3. The full finite arrow closure is the entire arrow category

For \(X\in\mathcal E\), put \(dX=(X\xrightarrow{\mathrm{id}}X)\) and \(zX=(0\to X)\). Let \(\mathcal C\) be a full replete subcategory of \(\operatorname{Arr}(\mathcal E)\) containing all \(dX\) and \(zT\), and closed under finite limits and finite colimits in the arrow category. We prove

\[
\mathcal C=\operatorname{Arr}(\mathcal E).
\]

First \(z(T\times K_{\mathcal E})=zT\times dK_{\mathcal E}\) lies in \(\mathcal C\). The pushout of

\[
dK_{\mathcal E}\longleftarrow z(T\times K_{\mathcal E})\longrightarrow zT
\]

is the canonical join arrow

\[
j:K_{\mathcal E}\longrightarrow T*K_{\mathcal E}.
\]

The preceding join calculation identifies the codomain with \(1\). Repleteness therefore puts \(K_{\mathcal E}\to1\) in \(\mathcal C\).

Loop this arrow using the pullback of the two maps from \(d1\) given by the basepoint. This puts

\[
u:\Omega K_{\mathcal E}\longrightarrow1
\]

in \(\mathcal C\).

There are two maps \(d1\to u\), using respectively the constant loop and the loop \(a\) on domains, and the identity of \(1\) on codomains. Take their pullback in the arrow category. Its domain is

\[
1\times_{\Omega K_{\mathcal E}}1\simeq0,
\]

since the corresponding pullback in spaces is empty by Part II, §1, and the constant-value functor into an infinity-topos preserves finite limits and initial objects. Its codomain is \(1\times_11=1\). Hence \(z1\in\mathcal C\).

For every \(X\), the product \(z1\times dX\) is \(zX\), so all \(zX\) lie in \(\mathcal C\). Finally, for any arrow \(f:X\to Y\), the pushout

\[
zY\longleftarrow zX\longrightarrow dX
\]

is exactly \(f:X\to Y\). Therefore every arrow belongs to \(\mathcal C\). \(\square\)

This proof does not assume closure under composition, an infinite-colimit closure, or an object classifier in the generated category. It uses only the displayed finite constructions and calculations in the ambient infinity-topos.

## 4. Consequences for the proposed counterexamples

In \(\mathcal E=\mathcal S/B\), a chosen basepoint \(T=(*\to B)\) is an effective epimorphism onto the terminal object whenever \(B\) is connected. Thus the preceding theorem applies to every connected base \(B\), including all rational, mod-two, integral, and mixed-prime replacements considered so far.

Consequently none of these choices can make the finite-limit/finite-colimit closure of all identities and \(0\to T\) have only invertible arrows between bounded-truncated endpoints. The closure is the full arrow category. In particular the conditional counterexample criterion cannot be applied through this construction.

The same argument applies to any finite-limit- and finite-colimit-preserving functor \(F:\mathcal E\to\mathcal D\) sending \(T\) to the initial object. The full subcategory of arrows inverted by \(F\) is closed under finite limits and finite colimits and contains all identities and \(zT\), so it contains \(z1\). This forces \(F0\simeq F1\), and hence \(0_{\mathcal D}\simeq1_{\mathcal D}\). It also forces the entire image of \(F\) to be equivalent to this zero object: applying \(F\) to \(X\times0_{\mathcal E}\simeq0_{\mathcal E}\) gives \(FX\times0_{\mathcal D}\simeq0_{\mathcal D}\), while \(0_{\mathcal D}\simeq1_{\mathcal D}\) gives \(FX\times0_{\mathcal D}\simeq FX\).

For an arbitrary target \(\mathcal D\), equality of its initial and terminal objects does **not** imply that \(\mathcal D\) is degenerate; stable infinity-categories supply counterexamples. If its initial object is strict, as in an infinity-topos, then \(0_{\mathcal D}\simeq1_{\mathcal D}\) does imply degeneracy. The conclusion needed here is the weaker unconditional one: a closed Ind reflector with \(T\) in its kernel and distinct initial and terminal local objects cannot be left exact on the image of \(\mathcal E\).



---

## C. Ordinary Ind-completion fails finite descent

## Theorem

Let \(\mathcal C\) be a small infinity-category with finite limits and finite colimits. If every finite colimit in \(\operatorname{Ind}_\omega(\mathcal C)\) is van Kampen, then \(\mathcal C\) is degenerate.

Here a degenerate category is equivalent to the terminal category. Thus, for every nondegenerate \(\mathcal C\) as above, its ordinary Ind-completion fails finite van Kampen descent. The conclusion is stronger than merely saying that this Ind-completion is not an infinity-topos.

## 1. Finite descent determines the loop of the circle when countable coproducts exist

Let \(\mathcal D\) have finite limits, finite colimits, and countable coproducts. Assume its finite colimits are van Kampen. Write

\[
S=1\amalg_{1\amalg1}1,
\qquad
A=\coprod_{n\in\mathbb Z}1,
\]

and let \(s:A\to A\) shift the summand indexed by \(n\) to the summand indexed by \(n+1\).

There is a natural transformation of spans

\[
\begin{matrix}
A&\longleftarrow&A\amalg A&\longrightarrow&A\\
\downarrow&&\downarrow&&\downarrow\\
1&\longleftarrow&1\amalg1&\longrightarrow&1.
\end{matrix}
\tag{1}
\]

The upper left map is \((\operatorname{id},\operatorname{id})\), the upper right map is \((\operatorname{id},s)\), and the middle vertical map distinguishes the two summands. Both naturality squares are cartesian. Indeed, finite coproducts are universal and disjoint by their van Kampen property, so the pullback of either \(A\to1\) to \(1\amalg1\) is \(A\amalg A\); changing one summand map by the equivalence \(s\) does not change cartesianness.

Let

\[
E=A\amalg_{A\amalg A}A.
\]

Then \(E\simeq1\). One way to verify this without any descent assertion is to expand each copy of \(A\) into its countable coproduct. The resulting diagram is the constant diagram at \(1\) indexed by the cellular incidence category of the graph with vertices

\[
\{L_n,R_n:n\in\mathbb Z\}
\]

and edges joining \(L_n\) to \(R_n\) and \(L_n\) to \(R_{n+1}\). The nerve of this incidence category is a subdivision of a two-sided infinite line, hence contractible. Mapping this colimit into any \(Z\in\mathcal D\) gives the limit of the constant mapping-space diagram at \(\operatorname{Map}_{\mathcal D}(1,Z)\) over a contractible space. Therefore \(\operatorname{Map}_{\mathcal D}(E,Z)\simeq\operatorname{Map}_{\mathcal D}(1,Z)\), naturally in \(Z\), proving \(E\simeq1\).

Only the indicated countable coproducts and one pushout are required for this calculation. The inclusion of any fixed vertex, such as \(L_0\), gives an equivalence \(1\to E\). Under that equivalence, the induced map \(E\to S\) is the basepoint inclusion of the left copy of \(1\) into \(S\).

Now apply van Kampen descent to the lower pushout in (1). Since the transformation of spans is cartesian, the colimit square over either vertex is cartesian. Thus

\[
\begin{matrix}
A&\longrightarrow&E\simeq1\\
\downarrow&&\downarrow\\
1&\longrightarrow&S
\end{matrix}
\]

is a pullback. Consequently

\[
\boxed{\ \Omega S=1\times_S1\simeq\coprod_{n\in\mathbb Z}1.\ }
\tag{2}
\]

This identification follows from finite van Kampen descent and the existence of the countable coproduct. No topos hypothesis is used.

## 2. A countable coproduct of terminal objects cannot be compact

Continue to assume finite van Kampen descent, and suppose \(\mathcal D\) also has filtered colimits. If \(A=\coprod_{\mathbb Z}1\) were compact, then the identity of \(A\) would factor, up to homotopy, through one finite subcoproduct

\[
A_F=\coprod_{n\in F}1
\quad (F\subseteq\mathbb Z\text{ finite}),
\]

because

\[
A\simeq\operatorname*{colim}_{F\subseteq\mathbb Z,\ F\text{ finite}}A_F.
\]

Choose \(n\notin F\). Composing the factorization of \(\operatorname{id}_A\) with the n-th summand inclusion gives a factorization of \(1\to A\) through \(A_F\). But the decomposition

\[
A\simeq A_F\amalg A_{\mathbb Z\setminus F}
\]

is a binary coproduct, and its summands are disjoint. Its pullback along the n-th summand inclusion therefore gives

\[
A_F\times_A1\simeq0.
\]

The alleged factorization supplies a map \(1\to0\). Van Kampen descent for the empty colimit makes the initial object strict, so this map forces \(1\simeq0\), and then every object of \(\mathcal D\) is initial. Thus \(\mathcal D\) is degenerate.

Combining this argument with (2): in a nondegenerate category with the indicated colimits and finite van Kampen descent, the based loop object of the circle copower cannot be compact.

## 3. Application to ordinary Ind-completion

Put \(\mathcal D=\operatorname{Ind}_\omega(\mathcal C)\), and let \(y:\mathcal C\to\mathcal D\) be Yoneda. This functor is fully faithful, preserves finite limits and finite colimits, and takes every object of \(\mathcal C\) to a compact object.

Form

\[
S_{\mathcal C}=1\amalg_{1\amalg1}1
\quad\text{and}\quad
Z_{\mathcal C}=1\times_{S_{\mathcal C}}1
\]

in \(\mathcal C\). Their Yoneda images are respectively the circle copower and its based loop object in \(\mathcal D\). In particular \(\Omega S_{\mathcal D}\simeq yZ_{\mathcal C}\) is compact.

The category \(\mathcal D\) has countable coproducts and filtered colimits. If it had finite van Kampen descent, Sections 1–2 would force it to be degenerate. Full faithfulness of \(y\) then forces \(\mathcal C\) to be degenerate. ∎

## Background reference

The properties of ordinary Ind-completion used in Section 3 are the compact-generation and finite-colimit universal properties of Ind, together with the finite-limit preservation of Yoneda; see Lurie, *Higher Topos Theory*, §5.3.5: https://www.math.ias.edu/~lurie/papers/HTT.pdf. The finite-descent obstruction itself is proved in Sections 1–2.



---

## D. A finite-descent category with no finite-exact functor to a nondegenerate genuine infinity-topos

## Statement and relevance

There exists a small infinity-category \(\mathcal C\) with finite limits, finite van Kampen colimits, and global \(n\)-truncation reflectors for every finite \(n\geq-2\), such that every functor

\[
F:\mathcal C\longrightarrow\mathcal E
\]

preserving finite limits and finite colimits, with \(\mathcal E\) a Grothendieck infinity-topos, forces \(\mathcal E\) to be degenerate.

In particular there is no fully faithful finite-exact embedding of this \(\mathcal C\) into a nondegenerate Grothendieck infinity-topos. This refutes the unrestricted embedding shortcut for the original truncation-descent problem. It does **not** refute truncation descent: the example below has the usual coordinatewise truncation-descent equivalences.

## 1. The cofinite filter product

Let \(\Phi\) be the filter of cofinite subsets of \(\mathbb N\), and let

\[
\mathcal F=\prod_{\Phi}\mathcal S
\]

be the filter product of the infinity-category of spaces. Its members can be represented by sequences \(X=(X_i)_{i\in\mathbb N}\). Mapping spaces are

\[
\operatorname{Map}_{\mathcal F}(X,Y)
\simeq\operatorname*{colim}_{N\in\mathbb N}
\prod_{i\geq N}\operatorname{Map}_{\mathcal S}(X_i,Y_i).
\tag{1.1}
\]

In particular, two represented maps \((f_i),(g_i)\) are homotopic exactly when \(f_i\simeq g_i\) for all sufficiently large \(i\). A represented map is an equivalence exactly when its coordinates are equivalences for all sufficiently large \(i\).

Primary reference: Nima Rasekh, *Filter Quotients and Non-Presentable (infinity,1)-Toposes*, https://arxiv.org/pdf/2001.10088, Theorem 2.26, Corollaries 3.5 and 3.7, and Example 3.11. Theorem 2.26 gives preservation of finite limits and colimits by the quotient construction; Example 3.11 is this cofinite filter product. Corollaries 3.5 and 3.7 give the two eventuality criteria just stated.

Finite limits and finite colimits are computed coordinatewise. Finite van Kampen descent also holds. One direct verification is to represent a finite cartesian diagram over a finite diagram on a sufficiently long tail. Each coordinate diagram in spaces satisfies van Kampen descent, and its descended member is its coordinatewise colimit. These colimits form a sequence in \(\mathcal F\). The cartesian comparison squares are coordinatewise equivalences on that tail. The same argument for maps proves full faithfulness of the comparison of slice categories. Equivalently, the finite slice-category comparison is the filtered colimit of the coordinatewise equivalences; finite limits of infinity-categories commute with filtered colimits.

Global truncations are computed coordinatewise:

\[
\tau_n^{\mathcal F}(X_i)=(\tau_n^{\mathcal S}X_i).
\tag{1.2}
\]

For completeness, a represented morphism is \(n\)-truncated in \(\mathcal F\) exactly when its coordinates are \(n\)-truncated on a tail. This follows by induction from the iterated-diagonal characterization of truncatedness and the eventual-equivalence criterion. Every \(n\)-truncated target can therefore be represented on a tail by \(n\)-truncated spaces. Applying the ordinary spacewise adjunction to (1.1) proves (1.2). This argument includes all finite \(n\geq-2\) and does not assume that the filter product is presentable.

The diagonal characterization used here is Lurie, *Higher Topos Theory*, Lemma 5.5.6.15, https://www.math.ias.edu/~lurie/papers/HTT.pdf.

## 2. Three maps of constant sequences

Let \(1\) and \(2=1\amalg1\) denote the constant sequences of the corresponding spaces. Form the circle and its loop space by finite operations:

\[
S^1_{\mathcal F}=1\amalg_{1\amalg1}1,
\qquad
Z=1\times_{S^1_{\mathcal F}}1.
\]

They are the constant sequences \((S^1)_i\) and \((\mathbb Z)_i\), respectively. Let \(\bot,\top:1\rightrightarrows2\) be the two coproduct sections. For each ordinary integer \(n\in\mathbb Z\), write \(\underline n:1\to Z\) for the constant sequence with value \(n\).

Define two further maps

\[
\delta:1\to Z,
\qquad
\chi:Z\to2
\]

by the coordinatewise formulas

\[
\delta_i(*)=i,
\qquad
\chi_i(m)=
\begin{cases}
\top,&m=i,\\
\bot,&m\ne i.
\end{cases}
\tag{2.1}
\]

For every fixed ordinary integer \(n\), the equality \(\chi_i(n)=\bot\) holds on a cofinite set of indices. In contrast, \(\chi_i(\delta_i(*))=\top\) for every index. Therefore

\[
\chi\underline n\simeq\bot\quad\text{for every }n\in\mathbb Z,
\qquad
\chi\delta\simeq\top.
\tag{2.2}
\]

The map \(\chi\) is not homotopic to the constant map \(\bot\): its coordinates are nonconstant for every index, so Corollary 3.5 of Rasekh's paper applies. The equality \(\chi\delta=\top\ne\bot\) gives a second direct certificate.

## 3. No finite-exact functor can land in a nondegenerate genuine infinity-topos

Suppose \(F:\mathcal F\to\mathcal E\) preserves finite limits and finite colimits, where \(\mathcal E\) is a Grothendieck infinity-topos. The finite constructions of the preceding section give

\[
F(S^1_{\mathcal F})\simeq S^1\otimes1_{\mathcal E},
\qquad
F(Z)\simeq\Omega(S^1\otimes1_{\mathcal E})
\simeq\mathbb Z\otimes1_{\mathcal E}
\simeq\coprod_{n\in\mathbb Z}1_{\mathcal E}.
\tag{3.1}
\]

The middle equivalence follows first in presheaf infinity-topoi by evaluation, then in every Grothendieck infinity-topos by left-exact sheafification. Under (3.1), \(F(\underline n)\) is the \(n\)-th coproduct section. To check this identification, choose the orientation loop supplied by the circle's pushout cocone. The section \(\underline n\) is its fixed finite winding number \(n\), using concatenation and inversion of based loops. Finite-limit and finite-colimit preservation preserves that cocone, the loop construction, and each such finite concatenation. It therefore preserves the individual integer sections, without assuming preservation of an infinite coproduct in the source.

Applying \(F\) to the first identities in (2.2), the restriction of \(F\chi\) to every coproduct summand in (3.1) is \(F\bot\). The coproduct universal property gives

\[
F\chi\simeq F\bot\circ!:FZ\to F2.
\]

Precompose with \(F\delta\) and use the second identity in (2.2). This yields

\[
F\top\simeq F\bot:1_{\mathcal E}\rightrightarrows
1_{\mathcal E}\amalg1_{\mathcal E}.
\]

The two coproduct sections of an infinity-topos are disjoint. If they are homotopic, their pullback is both initial and terminal. Thus \(0_{\mathcal E}\simeq1_{\mathcal E}\), and the strictness of the initial object makes \(\mathcal E\) degenerate.

This proves a stronger conclusion than absence of a faithful embedding: no finite-exact functor to any nondegenerate Grothendieck infinity-topos exists.

## 4. Reduction to a small category with all the original hypotheses

Fix a Grothendieck universe \(\mathbb U\) containing \(\mathbb N\), and let \(\mathcal S\) above mean the \(\mathbb U\)-small spaces. Then \(\mathcal F\) is locally \(\mathbb U\)-small: formula (1.1) uses only \(\mathbb U\)-small products and colimits.

Construct a sequence of full subcategories as follows. Begin with the terminal sequence. At the next stage, add a choice of every finite limit and finite colimit of every finite diagram in the preceding full subcategory, and add \(\tau_n^{\mathcal F}X\) for each preceding member \(X\) and each finite \(n\geq-2\). Repeat for all natural-number stages. Each stage has a \(\mathbb U\)-small set of chosen representatives: the previous stage is small, the ambient mapping spaces are small, and the collection of finite simplicial indexing sets is small. Their countable union is small. Let \(\mathcal C\) be the full subcategory on these representatives; alternatively take its replete essential image and a small equivalent skeleton.

Every finite diagram in \(\mathcal C\) uses finitely many vertices and therefore lies in a single stage. Its chosen finite limit and colimit are in the next stage. The same is true of the chosen truncations. Consequently \(\mathcal C\) is small, closed under the ambient finite limits and finite colimits, and closed under all the ambient global truncation reflectors.

Finite van Kampen descent is inherited by such a full subcategory. A cartesian diagram with its members in \(\mathcal C\) descends in \(\mathcal F\) to its finite colimit, which belongs to \(\mathcal C\). Fullness preserves the resulting equivalence on spaces of maps. Intrinsic truncatedness agrees with ambient truncatedness because the iterated-diagonal criterion uses only finite limits and equivalences. Hence the ambient truncation adjunctions restrict to the required global truncation adjunctions of \(\mathcal C\).

The finite constructions ensure that \(1,2,S^1_{\mathcal F},Z\) belong to \(\mathcal C\). Fullness supplies all the maps \(\underline n,\delta,\chi,\bot,\top\) used in Section 2. Therefore Section 3 applies unchanged to any finite-exact functor \(\mathcal C\to\mathcal E\).

## 5. What this example does and does not prove

The example proves that finite van Kampen descent plus all global truncation reflectors does not imply the existence of a finite-exact embedding into a genuine infinity-topos. It also shows that the loop object of the circle need not be the external countable coproduct of the terminal object under those axioms. The maps in (2.2) directly obstruct that coproduct universal property.

It does not contradict truncation descent. In the filter product, for each fixed finite truncation degree, all the relevant maps and their truncation conditions are represented on a tail. The standard equivalence for spaces is then applied coordinatewise. In the small full subcategory \(\mathcal C\), the descended total space is obtained by the relevant ambient global truncation of the original total space and therefore remains in \(\mathcal C\). The coordinatewise equivalences restrict accordingly.

Nor does this result refute an embedding statement that asks to preserve and reflect only one finite list of relations: (2.2) uses every ordinary integer section. Its role is to exclude a single functor preserving the full finite-limit and finite-colimit structure.


---

## E. The nilpotence ideal remains a presheaf counterexample, but its proposed categorical closures fail

The ideal below is valid. The attempted promotion of this ideal to the original categorical counterexample is disproved after the construction, rather than left as an open closure lemma.

### A cohomological ideal excluding every bounded truncation level

Set

\[
B=\prod_{j\ge1}K(\mathbb F_2,d_j),\qquad d_j=j+1,
\qquad E=\mathcal S/B,
\qquad T=(*\to B).
\]

Let c_j ∈ H^{d_j}(B;F₂) be the pullback of the universal mod-two cohomology class from the j-th factor. Define I to be the full subcategory of maps a:A → B such that, for each j, there is an integer m ≥ 1 with

\[
(a^*c_j)^m=0\quad\text{in }H^{md_j}(A;\mathbb F_2).
\]

The exponent may depend on both A and j. No common exponent is assumed.

### 2.1 Downward and finite-colimit closure

If A → B belongs to I and X → A is any map over B, then X belongs to I by naturality of cup products. Thus I is closed under domains of maps into its objects. In particular it is closed under every nonempty finite limit: project a limit to any vertex of the diagram.

The initial object belongs to I. Finite coproducts belong to I whenever their summands do, by taking the maximum of the finitely many nilpotence exponents for each fixed j.

For a homotopy pushout P = A ⨿_C D, suppose the pullbacks of c_j are nilpotent on A and D. Choose m so that α = c_j^m restricts to zero on both. The Mayer–Vietoris sequence puts α in the image of the connecting homomorphism from H^{md_j-1}(C;F₂). Write α = δβ. Module compatibility of the connecting homomorphism gives

\[
\alpha^2=\delta(\beta\smile\alpha|_C)=0.
\]

Thus c_j^{2m} vanishes on P. This applies separately to every j. Since initial objects, finite coproducts, and pushouts generate finite colimits, I is closed under finite colimits.

The object T belongs to I because all positive-degree cohomology classes vanish after pullback to a point. No positive power of the universal class u_d of K(F₂,d) vanishes: let

\[
g:(\mathbb {RP}^{\infty})^d\longrightarrow K(\mathbb F_2,d)
\]

classify the product x₁⋯x_d of the degree-one generators. Its pullback of u_d^m is (x₁⋯x_d)^m, which is nonzero in the polynomial ring F₂[x₁,…,x_d] for every m ≥ 1. The inclusion of the j-th factor into B therefore proves that no power of c_j vanishes on B. Thus 1_E does not belong to I. This argument does not require a calculation of the entire cohomology ring of an Eilenberg–Mac Lane space.

### 2.2 No noninitial bounded-truncated object belongs to I

Let p:A → B be n-truncated and noninitial. Its fibres are all equivalent to a nonempty n-truncated space F, because B is connected. The family is classified by a map

\[
B\longrightarrow B\operatorname{Aut}(F).
\]

The space BAut(F) is (n+1)-truncated. Choose j with d_j > n+1. The restriction of the classification map to K(F₂,d_j) is nullhomotopic, because that factor is (d_j-1)-connected. Consequently the restricted family is equivalent to

\[
F\times K(\mathbb F_2,d_j)\longrightarrow K(\mathbb F_2,d_j).
\]

Choosing a point of F gives a section. If a positive power of c_j vanished on A, it would vanish on this restricted total space, and pulling back along the section would make the same power of the universal class vanish on K(F₂,d_j). That contradicts the calculation above. Hence A does not belong to I. □

### 2.3 A further closure operation

For A ∈ E define

\[
P(A)=1_E\times_{1_E\amalg_A1_E}1_E,
\]

using the two different coproduct maps to the pushout. If A ∈ I, then P(A) ∈ I.

Fix j and m with c_j^m|_A = 0. A chosen nullhomotopy defines a map over B

\[
1_E\amalg_A1_E\longrightarrow B\times K(\mathbb F_2,md_j)
\]

whose restrictions to the two copies of 1_E are respectively the section c_j^m and the zero section. Taking their pullback gives a map from P(A) to the zero locus of c_j^m. Therefore c_j^m vanishes on P(A). Repeating for every j proves the claim. □

### What the ideal gives in an Ind-completion

Enlarge the ambient universe so that E and I are small for the following construction. Let y:E → Ind_ω(E) be Yoneda, and put

\[
U=\operatorname*{colim}_{A\in I}yA.
\]

The indexing category is filtered because it is nonempty and has finite colimits. Evaluating at W gives

\[
U(W)\simeq
\begin{cases}
*,&W\in I,\\
\varnothing,&W\notin I.
\end{cases}
\]

For W outside I every mapping space Map(W,A) is empty by downward closure. For W in I the category of maps W → A with A ∈ I has initial object id_W, so its groupoid completion is contractible. Hence U is subterminal.

This also supplies a truncated finite-colimit-continuous presheaf that does not respect global truncation. Namely U(T) = *, whereas U(τ₀^E T) = U(1_E) = ∅. Here B is simply connected because every d_j≥2, so the fibers ΩB of T→1_E are connected; this proves τ₀^E T≃1_E. Finite-colimit continuity follows either from the filtered-colimit expression or directly from

\[
\operatorname*{colim}D\in I
\quad\Longleftrightarrow\quad
D(k)\in I\text{ for every }k
\]

for finite diagrams. This presheaf is not a counterexample to TD in E, which is an infinity-topos.

There is no expression of U as a filtered colimit of representable bounded-truncated objects: any such representable mapping to U would come from a bounded-truncated member of I, and therefore would be initial. In particular U is intrinsically (-1)-truncated in Ind(E), but does not belong to Ind(E_{≤n}) for any finite n.



---


### Why the closed reflector cannot have the required exactness

Keep the ideal \(I\), its subterminal ind-presheaf \(U\), and the Yoneda functor \(y:\mathcal E\to\operatorname{Ind}_\omega(\mathcal E)\) just defined. The proposed closed reflection is

\[
L(X)=X\amalg_{U\times X}U.
\]

Finite products distribute over finite colimits in this Ind-category. For the needed products and pushout spans, the finite poset diagrams can be expressed as filtered diagrams of such diagrams in \(\mathcal E\); use finite distributivity there and commutation of filtered colimits with finite limits. The initial-object case is immediate. In particular \(U\times L(X)\simeq U\). The pushout mapping property then shows that \(L\) reflects onto the full subcategory satisfying \(U\times X\simeq U\). Its initial local object is \(U\), its terminal local object is \(y1\), and these are distinct because \(1\notin I\). Also \(L(yT)\simeq U\).

If \(L\circ y\) preserved finite limits, it would be a finite-limit- and finite-colimit-preserving functor from the genuine infinity-topos \(\mathcal E\) into that local category, sending \(0\to T\) to an equivalence while keeping the images of \(0\) and \(1\) distinct. Part IV.B rules this out. Thus the required left exactness is false, not an outstanding lemma.

### Why the all-diagonal arrow class is not closed under finite colimits

Define

\[
\mathcal A_I=
\{f:X\to Y:\ \forall Y'\to Y,\quad
X\times_Y Y'\in I\Longrightarrow Y'\in I\},
\]

and

\[
\mathcal W=\{f:\Delta^k f\in\mathcal A_I\text{ for all }k\ge0\}.
\]

The reverse membership implication in the definition of \(\mathcal A_I\) follows from downward closure of \(I\). This class consists of the universal equivalences of the subterminal presheaf \(U\), and is closed under composition, pullback, and finite colimits. For finite colimits, pull the diagram back to a test arrow into its target colimit, use universality in \(\mathcal E\), and use the finite continuity of \(U\).

The class \(\mathcal W\) is closed under composition and pullback. For composition, the diagonal of a composite factors as a diagonal followed by a pullback of the next diagonal; iterate this observation. It is also closed under finite limits in the arrow category. For a pullback of arrows \(f_1\to f_0\leftarrow f_2\), the induced arrow factors as

\[
X_1\times_{X_0}X_2\longrightarrow
X_1\times_{Y_0}X_2\longrightarrow
Y_1\times_{Y_0}Y_2.
\]

The first arrow is a pullback of \(\Delta f_0\), and the second is a composite of pullbacks of \(f_1\) and \(f_2\). Products are handled by composition and pullback, and the terminal arrow is an equivalence.

Every identity arrow and \(0\to T\) belong to \(\mathcal W\). The latter assertion uses \(T\in I\) and the fact that its further diagonals are equivalences. However, \(0\to1\notin\mathcal A_I\): apply its defining condition with \(Y'=1\), using \(0\in I\) and \(1\notin I\).

If \(\mathcal W\) were closed under finite colimits as well, Part IV.B would force it to include every arrow, in particular \(0\to1\). This contradiction proves that \(\mathcal W\) is not closed under finite colimits. Thus this proposed counterexample fails its finite-colimit axiom.

The first join pushout in Part IV.B already witnesses failure: if its arrow \(j:K_{\mathcal E}\to1\) belonged to \(\mathcal W\), the two subsequent finite pullbacks would put \(0\to1\) in \(\mathcal W\), a contradiction. No all-small-colimit congruence theorem is invoked. The independent stronger failure of a one-diagonal closure lemma is supplied in the accompanying evidence document on finite décalage.

## Part V. Exact remaining statements

## 1. An equivalent monic-point criterion for TD(−1)

Under the original hypotheses, the stable-image theorem has proved full faithfulness on subobjects. The following condition is equivalent to the remaining essential surjectivity:

> For every monomorphism \(p:1\hookrightarrow P\), the square
> \[
> \begin{array}{ccc}
> 1&\xrightarrow{p}&P\\
> \Vert&&\downarrow\eta_P\\
> 1&\xrightarrow{\tau_{\le0}p}&\tau_{\le0}P
> \end{array}
> \]
> is cartesian.

**Proof that this condition implies TD(−1).** Given \(U\hookrightarrow Y\), form the pushout

\[
\begin{array}{ccc}
U&\longrightarrow&1\\
\downarrow&&\downarrow p\\
Y&\longrightarrow&P=Y\amalg_U1.
\end{array}
\]

A van Kampen pushout along a monomorphism is a pullback, and its other coprojection \(p\) is a monomorphism. Here is the cartesian family proving both assertions: over the span \(Y\leftarrow U\to1\), take the arrows \(U\to Y\), \(U\to U\), and \(1\to1\). Its first naturality square is cartesian because \(U\to Y\) is monic, and its second is cartesian by the identity map. Its total colimit is \(1\). Van Kampen descent therefore gives \(Y\times_P1\simeq U\) and \(1\times_P1\simeq1\). These prove the two assertions.

By the displayed monic-point condition,

\[
U\simeq Y\times_{\tau_{\le0}P}1.
\]

The map \(Y\to\tau_{\le0}P\) factors through \(\tau_{\le0}Y\). Consequently

\[
\overline U=\tau_{\le0}Y\times_{\tau_{\le0}P}1
\]

is a subobject of \(\tau_{\le0}Y\) whose pullback is \(U\). It is a subobject because a map from \(1\) to a zero-truncated object is a monomorphism. This proves essential surjectivity, hence TD(−1).

**Proof of the converse.** If TD(−1) holds, descend \(p:1\hookrightarrow P\). By the uniqueness and image formula in Part II, its descent is \(\operatorname{im}(1\to\tau_{\le0}P)\). The arrow \(1\to\tau_{\le0}P\) is itself a monomorphism, so its image is itself. The descended pullback square is precisely the claimed square. ∎

In particular, a globally zero-connected \(P\) with a proper monic point would be a counterexample. No such example satisfying all original assumptions has been verified here. The assertion that every such \(P\) is terminal has also not been proved here.

## 2. The diagonal-image comparison

The stable images constructed in Part II make

\[
R_Y=\operatorname{im}(\Delta_Y)\hookrightarrow Y\times Y
\]

available. This is an equivalence relation, as proved in Part III.B. Since \(\tau_{\le0}Y\) is zero-truncated, its diagonal is monic, and \(R_Y\) maps into

\[
Y\times_{\tau_{\le0}Y}Y\hookrightarrow Y\times Y.
\]

Proving that this comparison is an equivalence would prove the necessary saturation equality (R), hence TD(−1). A universal effective quotient of \(R_Y\) supplies this comparison, but the existence of that quotient has not been obtained from finite descent alone.

The new support theorem closes the earlier image-existence and image-stability gaps. It does not identify the left class of the image factorization with effective epimorphisms, and it does not supply the missing effective quotient merely by naming \(R_Y\).

## 3. Higher truncation descent and the requested weakest hypothesis

For general \(n\), the canonical formula and its proof obligations are those in Part I, Section 4. The finite-continuous presheaf reduction remains exact, but the general presheaf-locality lemma and its stated representability refinements are false. A valid proof must use additional properties of the full class of all truncated arrows.

Sequential van Kampen colimits are a proved sufficient added descent hypothesis. Universal effective groupoid realizations are another proved sufficient condition. This report has not proved a weakest added condition, and has not supplied the finite-only counterexample requested for a negative answer. Those are uncompleted requirements of Question 1.

The original main question and the essential-surjectivity part of its TD(−1) fallback therefore remain unresolved by this work.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial. Question 1 is unresolved. Of Question 2, full faithfulness is proved and essential surjectivity is open.** The response's internal label is "r3" (its own drafting rounds). This is the first response to this prompt.

- *Files.* The evidence zip is in `tools/researcher-checks/truncation-descent-evidence.zip`. The consolidated report is appended above. The zip also holds standalone notes: the finite-support proof, the image-relation criterion, the décalage counterexample and the rational-base obstruction.
- *Script.* I copied the package to a separate run directory and ran `python3 -B verify_truncation_descent_acyclic_complex.py` from there. Exit 0: both permutation relators hold, the generated group has order 60, the distinguished loop has non-trivial image, the cellular boundary has determinant ±1 with an integral inverse, and the post-killing calculations pass. This checks only the finite algebra behind the fixed acyclic complex used in Part II.
- *Results checked at argument level:*
  - *Theorem 7.1 (SVK suffices).* Exhaust N(Δ^op) by finite simplicial subsets to get van Kampen geometric realizations. Effectivity of groupoid objects then follows from décalage, and Theorem 6.1 (the ∞-pretopos embedding into sheaves) applies. I checked Steps 1 and 2. Step 3 cites SAG A.6.2.6, A.6.7.1 and A.6.7.4.
  - *Part V §1 (monic-point criterion).* TD(−1) is equivalent to: for every mono p : 1 ↪ P, the square from p to τ≤0 p is cartesian. I checked both directions. The forward one uses the van Kampen pushout P = Y ⊔_U 1, which is a pullback along the mono.
  - *Part II (stable images from finite descent).* Images exist, are pullback-stable, and are given by a fixed finite construction. I read the statement and the structure (support of a fixed finite acyclic complex, closed reflection along a subterminal). I did not re-derive the topology of the complex beyond the script.
- *Consequence for the project (spec §9.2, DESC-tr).* (SVK) asks every external sequence X₀ → X₁ → ⋯ to have a van Kampen colimit. The kernel's sequential colimits are internal: a family over ℕ with a shift, glued by one finite pushout (spec §9.7). They are van Kampen by finite DESC already, but they are not (SVK). The truncation tower in Theorem 7.1's proof is external. So **DESC-tr stays a clause**, and its derivability is open. This also applies to the variant with a natural numbers object.
- *Negative results, which rule out proof strategies only:*
  - The general presheaf-locality lemma is false.
  - Ind-completion does not preserve finite descent.
  - Not every such category embeds finite-exactly into a nondegenerate ∞-topos (a cofinite-filter example).
  - A full finite arrow closure is the whole arrow category.
  None of these is a counterexample to TD.
- *Follow-up.* `conjectures/outbox/truncation-descent-r2.md`. Its main question is the same general theorem, now with the proved reductions inlined. It adds a natural numbers object as the second main question, since that is the project's actual setting.
