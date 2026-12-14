# Detecting invertible cells of lax functor (∞,ω)-categories by their Gray atoms

## Setting and notation

Work in Cat_(∞,ω), the ∞-category of (∞,ω)-categories, with *coinductive* equivalences: a k-cell is invertible if it has an inverse up to invertible (k+1)-cells, coinductively. Equivalently, work in the coinductively complete (hypercomplete) theory.

Let ⊗ be Campion's Gray tensor product on Cat_(∞,ω) (arXiv 2311.00205, Theorem A). It is the unique biclosed monoidal structure for which the inclusion of Gray cubes is strong monoidal. Restricted to strongly loop-free Steiner complexes, it is the Steiner tensor (Cor. 3.5). Orientation: in D¹ ⊗ D¹ the 2-cell's source traverses the second factor first. This agrees with Ara–Maltsiniotis and with Gepner–Heine's ⊠ (arXiv 2510.10504, §2.8). Write Fun^lax(X, −) for the right adjoint of X ⊗ (−) and Fun^oplax(X, −) for the right adjoint of (−) ⊗ X. A map W → Fun^lax(X, Z) is the same as a map X ⊗ W → Z.

Dⁿ is the n-globe, with top cell τₙ. ℰⁿ is the walking coinductive n-equivalence: Dⁿ with τₙ freely made invertible. Equivalently, it is the pushout of Dⁿ along the inclusion of the forward cell into the free walking equivalence (Fujii–Hoshino–Maehara, arXiv 2511.09849, and Ozornova–Rovelli–Walde, arXiv 2603.11005, Def. 5.14). Let u : Dⁿ → ℰⁿ be the inclusion.

For an (∞,ω)-category X, call the *atoms over τₙ* the cells x ⊗ τₙ of X ⊗ Dⁿ, for x ranging over all cells of X (all dimensions, objects included). When X is a Steiner complex, these are generators of the Steiner tensor.

## What is known

1. **Invertible input gives invertible atoms.** X ⊗ u : X ⊗ Dⁿ → X ⊗ ℰⁿ sends every atom x ⊗ τₙ with dim x ≥ 1 to an invertible cell. The objects' atoms x ⊗ τₙ (x an object) are sent to invertible cells too, since they are images of τₙ. (In the Steiner case: tensoring a collapse with the other factor sends the total atom to an identity on the smaller box.)
2. **The 2-categorical case.** In strict 2-categories, an equivalence in the 2-category of lax transformations has invertible components and invertible naturality cells, and conversely. For X = D¹ and n = 1 in Cat_(∞,ω), the same holds: a lax transformation whose component and naturality cell are invertible is invertible in Fun^lax.
3. **Recursive (boundary-inclusive) version.** An r-cell of Fun^lax(B, C) is "strong" (factors through the cartesian product) iff its adjunct inverts **all** mixed cells, including those on boundary faces. Inverting the mixed cells over the top cell alone does not suffice for strongness. Counterexample: B = D¹, C = D³, a modification between two strong transformations that is not strong.
4. **Strict case.** The folk model structure on strict ω-categories is monoidal for the Gray tensor (Ara–Lucas, arXiv 1909.13564).
5. **(∞,2) case.** Gagna–Harpaz–Lanari and Haugseng (arXiv 2002.01037) treat lax transformations of (∞,2)-categories.

## Questions

**Q1 (main).** For every (∞,ω)-category X and every n ≥ 1, is X ⊗ u : X ⊗ Dⁿ → X ⊗ ℰⁿ the localization of X ⊗ Dⁿ at the set of atoms {x ⊗ τₙ : x a cell of X}? That is, for every Z, is restriction along X ⊗ u an equivalence from Map(X ⊗ ℰⁿ, Z) onto the union of components of Map(X ⊗ Dⁿ, Z) consisting of maps that send every atom to an invertible cell? Equivalently: is an n-cell σ of Fun^lax(X, Z) invertible iff its adjunct X ⊗ Dⁿ → Z inverts every atom x ⊗ τₙ? If the answer is no, give a counterexample, and the smallest set of cells whose inversion does give X ⊗ ℰⁿ.

**Q2.** The same for the other variable: is u ⊗ X : Dⁿ ⊗ X → ℰⁿ ⊗ X the localization at {τₙ ⊗ x}? Equivalently, is invertibility in Fun^oplax(X, Z) detected by the atoms?

**Q3 (fallback, only if Q1 is out of reach in general).** Q1 for X a strongly loop-free Steiner complex (for instance a globe Dᵐ or a Gray product of globes), where the atoms are generators.

A proof, a counterexample, or a published reference settles a question.


# Researcher Response 1

## Invertibility in lax and oplax functor categories: resolution

## Result

**Q1, Q2, and Q3 all have affirmative answers.** Work in the coinductively complete theory stipulated in the question, with Campion's Gray tensor and the stated orientation.

For every small \((\infty,\omega)\)-category \(X\) and every \(n\geq1\), the maps

\[
X\otimes u_n:X\otimes D^n\longrightarrow X\otimes\mathcal E^n,
\qquad
u_n\otimes X:D^n\otimes X\longrightarrow\mathcal E^n\otimes X
\]

are respectively the localizations at

\[
S_n(X)=\{x\otimes\tau_n:x\text{ is a cell of }X\},
\qquad
T_n(X)=\{\tau_n\otimes x:x\text{ is a cell of }X\}.
\tag{1}
\]

The indexing includes all dimensions, including dimension zero. In particular,

\[
\sigma\text{ invertible in }\operatorname{Fun}^{\mathrm{lax}}(X,Z)
\quad\Longleftrightarrow\quad
\widehat\sigma(x\otimes\tau_n)\text{ invertible for every }x,
\tag{2}
\]

and the corresponding assertion holds for \(\operatorname{Fun}^{\mathrm{oplax}}\).

The proof establishes the full mapping-space universal property: for an adjunct satisfying the condition, the homotopy fiber of restriction is contractible. It imposes no inversion condition on cells over proper boundary faces of \(D^n\).

For a strongly loop-free Steiner complex, **basis generators suffice in (1)**. The proof of this strengthening is in Section 9.

The argument below derives these conclusions from Campion's suspension decomposition and cube density. It does not assume the proposed atom-detection theorem, nor a comparison with a different model of the Gray tensor.

## 1. Conventions and the walking equivalence

Write \(\mathcal C\) for the coinductively complete theory, \(I=D^1\), \(e=\tau_1\), and \(*=D^0\). All mapping spaces and all colimits below are computed in \(\mathcal C\). In particular, a displayed pushout is an infinity-categorical pushout.

A cell \(x\) of dimension \(m\) means a map \(x:D^m\to X\). Its tensor with \(\tau_n\) means the composite

\[
D^{m+n}\xrightarrow{\iota_{m,n}}D^m\otimes D^n
\xrightarrow{x\otimes\mathrm{id}}X\otimes D^n,
\tag{3}
\]

where \(\iota_{m,n}\) selects the top generator of the Steiner tensor of the two globes. Thus the notation is meaningful even when \(X\) has no chosen cellular presentation. The right-variable notation is defined in the same way. To obtain a set of inversion conditions, one may choose representatives of the path components of \(\operatorname{Map}(D^m,X)\) for each \(m\); invertibility is unchanged along such paths.

Let \(\Sigma A\) denote the suspension with two vertices \(s,t\), hom-category \((\Sigma A)(s,t)=A\), identity endomorphism categories, and empty reverse hom-category. Write

\[
q_1:I\longrightarrow *,\qquad
q_n=\Sigma^{n-1}q_1:D^n\longrightarrow D^{n-1}.
\tag{4}
\]

The map \(q_1\) is the localization at \(e\): the walking invertible arrow is equivalent to a point. Section 2.2 shows that suspension preserves a specified cell localization. It follows that \(q_n\) is the localization at \(\tau_n\), and hence

\[
(D^n\xrightarrow{u_n}\mathcal E^n)
\simeq
(D^n\xrightarrow{q_n}D^{n-1})
\tag{5}
\]

in the category under \(D^n\). We may therefore prove the assertions using \(q_n\).

This is an equivalence in the stipulated complete theory, not an assertion that a free cellular walking coinductive equivalence is strictly a globe. Ozornova–Rovelli–Walde distinguish these notions: their Definition 5.14 is a walking coinductive isomorphism before completion, and Remark 5.15 says its tautological arrow is not yet invertible there. Lemma 5.23 and Definition 5.25 impose the completion used here. Their Remark 2.2 also confirms that Gepner–Heine's terminology “hypercomplete” agrees with this coinductive completeness. [ORW]

## 2. Localization lemmas

For positive-dimensional cells \(S\) of \(A\), a map \(\ell:A\to B\) is a localization at \(S\) when, for every \(Z\),

\[
\ell^*:\operatorname{Map}(B,Z)\longrightarrow\operatorname{Map}(A,Z)
\]

has homotopy fiber contractible over maps inverting \(S\), and empty over the other maps. Equivalently, it identifies its domain with the union of path components specified by that inversion condition.

### 2.1 Colimits of diagrams of localizations

Suppose \(A_i\to B_i\) is a natural transformation of diagrams indexed by a small infinity-category, and each map localizes a family \(S_i\). Then

\[
\operatorname*{colim}_i A_i\longrightarrow\operatorname*{colim}_i B_i
\tag{6}
\]

localizes the images of all the \(S_i\).

**Proof.** Mapping into \(Z\) turns (6) into the limit of the restriction maps. A point \(f\) in the target determines a compatible family \(f_i\). Its homotopy fiber is the limit of the homotopy fibers over \(f_i\).

If every \(f_i\) inverts \(S_i\), all these fibers are contractible. The diagram of fibers is therefore equivalent to the constant terminal diagram, so its limit is contractible. If any \(f_i\) does not invert \(S_i\), the corresponding fiber is empty; the limit, which maps to that fiber, is empty. This proves the assertion. \(\square\)

In particular, pushouts and coproducts preserve specified cell localizations. Also, if \(A\to B\) localizes \(S\), and \(B\to C\) localizes the images of cells \(T\) of \(A\), their composite localizes \(S\cup T\). This follows by applying the two universal properties successively.

The contractible-fiber argument is what provides compatibility across a diagram. No independent choice of inverses, followed by an additional coherence assertion, is required.

### 2.2 Suspension of a localization

If \(A\to B\) localizes positive-dimensional cells \(S\), then

\[
\Sigma A\longrightarrow\Sigma B
\tag{7}
\]

localizes their suspensions \(\Sigma S\).

**Proof.** Both mapping spaces in the restriction along (7) map to the same space of pairs of vertices of \(Z\). Over a fixed pair \((a,b)\), restriction identifies with

\[
\operatorname{Map}(B,Z(a,b))
\longrightarrow
\operatorname{Map}(A,Z(a,b)).
\]

A suspended cell is invertible in \(Z\) exactly when the corresponding cell is invertible in \(Z(a,b)\): a coinductive inverse tower in the latter is the same tower with all dimensions increased by one in \(Z\). The claimed empty-or-contractible fiber description follows from the localization property of \(A\to B\). This same observation shows that coinductive completeness is preserved by taking hom-categories, so these are valid test categories. \(\square\)

Applying (7) repeatedly to \(q_1\) proves (5).

### 2.3 A pushout presentation

If \(s:D^{d(s)}\to A\) ranges over \(S\), then

\[
A[S^{-1}]
\simeq
A\underset{\coprod_{s\in S}D^{d(s)}}{\amalg}
\coprod_{s\in S}D^{d(s)-1},
\tag{8}
\]

where the second map is the coproduct of the \(q_{d(s)}\).

Indeed, mapping this pushout into any \(Z\) gives the product of the extension fibers for all the cells \(s\). Each is contractible exactly when its cell is inverted. Thus (8) has precisely the required universal property. The infinity-categorical pushout is essential here; (8) is not an instruction to impose strict equations in a fixed presentation of \(A\).

## 3. The Gray suspension decomposition

Campion's Lemma 3.6 gives a natural pushout

\[
I\otimes\Sigma C
\simeq
F(C)\underset{K(C)}{\amalg}H(C),
\tag{9}
\]

where

\[
\begin{aligned}
F(C)&=((\Sigma C)\vee I)
       \underset{\partial I}{\amalg}
       (I\vee(\Sigma C)),\\
K(C)&=\Sigma((\partial I)\otimes C),\\
H(C)&=\Sigma(I\otimes C).
\end{aligned}
\tag{10}
\]

Here \(A\vee B\) glues the designated final vertex of \(A\) to the designated initial vertex of \(B\). The map from \(K(C)\) sends its two copies of \(C\), after suspension, to the two composable routes from \((0,s)\) to \((1,t)\). [C1, Lemma 3.6]

The formula is proved in the flagged theory. It passes to \(\mathcal C\) because coinductive completion is a colimit-preserving strong monoidal reflector. Its compatibility with suspension follows from the suspension–hom adjunction and closure of complete categories under hom-categories. [C1, Definition 1.33 and Corollary 3.15]

For globes, the generator identifications in (9) are those of the strict Steiner tensor, by the same lemma and Corollary 3.5. We make those identifications explicit in the proof, to fix the orientation.

## 4. The interval theorem

**Proposition.** For every \(n\geq1\),

\[
I\otimes q_n:I\otimes D^n\longrightarrow I\otimes D^{n-1}
\tag{11}
\]

is the localization at the three cells

\[
a_0=0\otimes\tau_n,\qquad
a_1=1\otimes\tau_n,\qquad
b=e\otimes\tau_n.
\tag{12}
\]

### 4.1 Base case \(n=1\)

Label the square's four edges

\[
a_i=i\otimes e\quad(i=0,1),\qquad
h_j=e\otimes j\quad(j=0,1).
\]

Its top cell has source and target

\[
b:h_1\circ a_0\Longrightarrow a_1\circ h_0.
\tag{13}
\]

Thus the source traverses the second tensor factor first, as required.

Apply (9) with \(C=*\). The category \(F(*)\) is the boundary square: the path \(a_0\) followed by \(h_1\), and the path \(h_0\) followed by \(a_1\), glued at their initial and final vertices. The category \(K(*)=\Sigma(\partial I)\) has two parallel arrows, mapped to those two composites. Finally \(H(*)=\Sigma I=D^2\), with the two arrows as its source and target. Consequently,

\[
I\otimes I\simeq F(*)\amalg_{\Sigma(\partial I)}D^2.
\tag{14}
\]

Localize \(a_0\) in the first path and \(a_1\) in the second. A path of two arrows is \(I\amalg_* I\); localizing either specified arrow replaces that copy of \(I\) by \(*\), leaving the other interval. By Section 2.1, these operations localize \(F(*)\) at \(a_0,a_1\). The result has the two parallel remaining arrows \(h_1,h_0\). The map from \(\Sigma(\partial I)\) to this result is an equivalence, with its first arrow sent to \(h_1\) and second to \(h_0\).

Pushing this localization through (14) therefore gives

\[
I\otimes I\longrightarrow D^2,
\]

which localizes \(a_0,a_1\) and sends \(b\) to \(\tau_2\). Composing with \(q_2:D^2\to I\) additionally localizes \(b\). The composite sends \(a_0,a_1\) to identities and \(h_0,h_1\) to \(e\); it is \(I\otimes q_1\). This proves the base case.

This argument uses the oriented square directly. It does not require a generic formula identifying a quotient of \(I\otimes C\) with a suspension under a possibly different duality convention.

### 4.2 Induction step

Let \(n\geq2\), assume the proposition at \(n-1\), and apply (9) to

\[
C=D^{n-1}\xrightarrow{q_{n-1}}D^{n-2}=C'.
\]

Because \(q_n=\Sigma q_{n-1}\), the induced map between the pushouts is (11). Each of the three maps in the span is a specified cell localization:

| Map | Cells inverted |
| --- | --- |
| \(F(C)\to F(C')\) | The top cells of its two copies of \(\Sigma C=D^n\) |
| \(K(C)\to K(C')\) | \(\Sigma(0\otimes\tau_{n-1})\) and \(\Sigma(1\otimes\tau_{n-1})\) |
| \(H(C)\to H(C')\) | Those two cells and \(\Sigma(e\otimes\tau_{n-1})\) |

The first row follows from the localization property of \(q_n\) and pushout stability. The second follows from coproduct and suspension stability. The third follows from the induction hypothesis and suspension stability.

To identify their images in \(I\otimes D^n\), let \(s,t\) be the two vertices of \(D^n\), and put

\[
h_s=e\otimes s:(0,s)\to(1,s),\qquad
h_t=e\otimes t:(0,t)\to(1,t).
\]

The first row of the table maps to \(a_0,a_1\). The three cells in its last row map respectively to

\[
h_t*_0 a_0,\qquad a_1*_0 h_s,\qquad b.
\tag{15}
\]

In (15), each \(h\) denotes its iterated identity when composed with an \(n\)-cell. Thus the first expression is postwhiskering by \(h_t\), and the second is prewhiskering by \(h_s\). The two cells from \(K(C)\) have these same two images.

These identifications follow from (9): the two suspended endpoint diagrams traverse the two boundary routes, and the suspended tensor generator maps to the total tensor generator. They also agree with (13) on the one-dimensional routes.

Section 2.1 now says that (11) localizes

\[
\{a_0,a_1,b,h_t*_0a_0,a_1*_0h_s\}.
\]

For \(n\geq2\), precomposition or postcomposition by a 1-cell is a functor on a hom-category, and therefore preserves invertibility of \((n-1)\)-cells there. Consequently, any map inverting \(a_0,a_1,b\) also inverts the last two cells. Conversely, the displayed set explicitly includes \(a_0,a_1,b\). The two inversion conditions are identical, proving the proposition. \(\square\)

The argument uses preservation under whiskering, never reflection under whiskering. The separate base case is necessary because composition of an equivalence 1-cell with an arbitrary 1-cell need not be an equivalence.

## 5. Tensoring any localization with the interval

Let \(A\to A[S^{-1}]\) localize cells \(s\) of positive dimension. Tensoring (8) on the left by \(I\) preserves the pushout. Each map

\[
I\otimes D^{d(s)}\longrightarrow I\otimes D^{d(s)-1}
\]

is the localization proved in Section 4. Pushout and coproduct stability therefore show that

\[
I\otimes A\longrightarrow I\otimes A[S^{-1}]
\tag{16}
\]

localizes

\[
\{0\otimes s,1\otimes s,e\otimes s:s\in S\}.
\tag{17}
\]

This is a consequence of the interval theorem; it has not been assumed as a property of Gray tensoring.

## 6. Gray cubes

Let \(Q_k=I^{\otimes k}\), including \(Q_0=*\). Applying (16) repeatedly to \(q_n\) proves that

\[
Q_k\otimes q_n:Q_k\otimes D^n\longrightarrow Q_k\otimes D^{n-1}
\tag{18}
\]

localizes the cells

\[
c_1\otimes\cdots\otimes c_k\otimes\tau_n,
\qquad c_i\in\{0,1,e\}.
\tag{19}
\]

Each expression \(c_1\otimes\cdots\otimes c_k\) is a generating cell of the Steiner cube. Associativity of the Steiner tensor identifies the iterated cells in (19) with the atoms in (3) for those generators. There are \(3^k\) such generators when all dimensions are counted.

## 7. Arbitrary \(X\): Q1

Gray cubes are dense in the flagged theory. [C2, Corollary 2.6] The cubes are finite-dimensional gaunt strict categories and are fixed by coinductive reflection. Density passes to that reflection: for a complete \(X\), the restricted nerve on cubes is the flagged restricted nerve of its image under the fully faithful inclusion. Equivalently, applying the reflector to its density presentation gives

\[
X\simeq\operatorname*{colim}_{(Q_k\to X)}Q_k.
\tag{20}
\]

The cube diagram here is indexed by the infinity-category of maps from cubes, so (20) retains their homotopies and compatibility data.

Tensoring preserves (20). Hence \(X\otimes q_n\) is the colimit of the maps (18). By Section 2.1 it is a localization at the images of (19) under all maps \(Q_k\to X\). Each such image is \(x\otimes\tau_n\), where \(x\) is the image of the corresponding cube generator. It follows that every

\[
f:X\otimes D^n\longrightarrow Z
\]

which inverts all cells in \(S_n(X)\) extends along \(X\otimes q_n\), with contractible extension fiber.

For the converse, it remains to check that \(X\otimes q_n\) inverts *every* cell in \(S_n(X)\), not merely the cube tests. If \(x:D^m\to X\), the image of its atom factors as

\[
D^{m+n}\longrightarrow D^m\otimes D^n
\longrightarrow D^m\otimes D^{n-1}
\longrightarrow X\otimes D^{n-1}.
\tag{21}
\]

The strict Steiner tensor \(D^m\otimes D^{n-1}\) has no nonidentity cells above dimension \(m+n-1\): its basis degrees are sums of degrees from the two factors. [AL, Theorem 2.8 and Section 2.9] Thus the top \((m+n)\)-cell in (21) maps to an identity. Its image in \(X\otimes D^{n-1}\) is invertible. This argument also covers \(m=0\).

Therefore restriction gives exactly

\[
\operatorname{Map}(X\otimes D^{n-1},Z)
\simeq
\operatorname{Map}(X\otimes D^n,Z)_{S_n(X)\text{-inv}}.
\tag{22}
\]

Replacing \(q_n\) by \(u_n\) using (5) proves Q1, including the full mapping-space statement.

By biclosedness, restriction in (22) identifies with

\[
\operatorname{Map}(\mathcal E^n,\operatorname{Fun}^{\mathrm{lax}}(X,Z))
\longrightarrow
\operatorname{Map}(D^n,\operatorname{Fun}^{\mathrm{lax}}(X,Z)).
\]

Its image is precisely the invertible \(n\)-cells, proving (2).

## 8. The other tensor variable: Q2

Let \((-)^{\mathrm{op}}\) reverse cells in every odd dimension. It preserves invertibility and has the tensor-reversing equivalence

\[
(A\otimes B)^{\mathrm{op}}
\simeq B^{\mathrm{op}}\otimes A^{\mathrm{op}}.
\tag{23}
\]

For the weak Gray product this is Gepner–Heine, Proposition 3.1.7 in version 2. On Steiner tensors it exchanges the two basis factors, as in Ara–Maltsiniotis, Proposition A.20. The latter's Proposition A.22 states the strict categorical version. [GH; AM]

Odd duality preserves the coinductive inverse condition, so it preserves the complete theory and its localizations. Apply Q1 to \(X^{\mathrm{op}}\) and to the odd dual of \(q_n\), identifying the dual globes with globes. Under (23), taking the odd dual back gives

\[
q_n\otimes X:D^n\otimes X\longrightarrow D^{n-1}\otimes X.
\]

The tested cells become \(\tau_n\otimes x\). Since duality preserves mapping spaces and invertibility, this is the localization at \(T_n(X)\). Equation (5) replaces \(q_n\) by \(u_n\), proving Q2 and its internal-hom formulation.

## 9. Steiner inputs: Q3 and the basis-only criterion

Q3 already follows from Q1. There is also a smaller sufficient test family for a Steiner presentation.

Let \(X=\nu K\), where \(K\) is strongly loop-free with unital basis \(B\). Tensoring such complexes gives generators indexed by pairs of basis elements. [AM, Appendix A; C1, Corollary 3.5] Consequently the tensor generators over \(\tau_n\) are

\[
b\otimes\tau_n\qquad(b\in B).
\tag{24}
\]

Suppose a functor \(f:X\otimes D^n\to Z\) inverts (24). Take any \(d\)-cell \(x\) of \(X\). Because \(\nu K\) is freely generated by its basis cells, \(x\) is a finite pasting of basis cells of dimensions at most \(d\), with identities. [AL, Theorem 2.8] Thus it factors through the strict subcategory generated by \(B_{\leq d}\).

More explicitly, let \(K_{\leq d}\) be the subcomplex equal to \(K\) in degrees at most \(d\) and zero above \(d\). It is strongly loop-free and unital, and \(\nu(K_{\leq d})\) is that generated subcategory. Its tensor with \(D^n\) is strongly loop-free of dimension at most \(d+n\). Its generators of dimension \(d+n\) are exactly

\[
b\otimes\tau_n\qquad(b\in B_d).
\]

Therefore \(x\otimes\tau_n\) is a finite pasting of those generators and identities on lower-dimensional cells. Pasting and whiskering preserve invertibility in that dimension. Its image under \(f\) is invertible. This proves that (24) implies the all-cell condition in (1).

Hence \(X\otimes u_n\) is the localization at (24); the dual statement holds for \(u_n\otimes X\).

This also corrects the wording in the source note: **basis cells** index tensor generators. An arbitrary cell \(x\) may be a composite, so \(x\otimes\tau_n\) need not itself be a generator.

## 10. Boundary cells and the strongness example

Invertibility of a higher transformation does not require its boundary transformations to be strong. The following example makes this explicit without using any disputed identification of strict and weak internal homs.

Let \(Z\) be the strict 2-category with one vertex, one 1-cell \(1\), and 2-endomorphisms of \(1\) indexed by \(\mathbb N\). Both 2-cell composition operations are addition; their interchange equation holds because addition is commutative. The identity 2-cell is \(0\), and a 2-cell is invertible exactly when its label is \(0\).

Let \(X=I\). The constant functors \(F,G:I\to Z\) admit a lax transformation \(\alpha:F\Rightarrow G\) whose two vertex components are \(1\) and whose naturality 2-cell for \(e\) is \(1\in\mathbb N\). The naturality cell is noninvertible.

Now take the identity 2-cell \(\mathrm{id}_\alpha\) in \(\operatorname{Fun}^{\mathrm{lax}}(I,Z)\). It is invertible because it is an identity. Its adjunct sends both vertex atoms over \(\tau_2\) to identity 2-cells, and the mixed atom over \(\tau_2\) to an identity 3-cell. Nevertheless, its two boundary transformations are \(\alpha\), whose naturality 2-cell remains noninvertible.

Thus all top atoms can be inverted while a boundary mixed cell is not. The adjunct cannot factor through \(I\times D^2\): such a factorization would restrict on each boundary face to one through \(I\times D^1\), where the square interchange is an identity, contradicting the naturality label \(1\).

This is consistent with (2) and explains why boundary inversion does not belong in the criterion. The source note's proposed example, a nonstrong modification between strong transformations, points in the other direction: it shows that strong boundaries do not by themselves make the entire modification strong. It does not establish the claimed insufficiency of top-only inversion. The identity-modification example above supplies that distinction.

## 11. General localization consequence

The same proof gives, for any family \(S\) of positive-dimensional cells of \(A\),

\[
X\otimes A\longrightarrow X\otimes A[S^{-1}]
\]

as the localization at \(\{x\otimes s:x\text{ a cell of }X,\ s\in S\}\), and the corresponding result on the other side. Apply \(X\otimes-\) to (8) and use Q1 for each summand. This consequence records the precise preservation property established by the argument.

## 12. Resolution status and references

| Question | Resolution | Proof |
| --- | --- | --- |
| Q1: arbitrary \(X\), lax internal hom | Yes, with the stated all-cell family | Sections 2–7 |
| Q2: other tensor variable | Yes, with \(\tau_n\otimes x\) | Section 8 |
| Q3: strongly loop-free Steiner \(X\) | Yes; basis generators already suffice | Section 9 |
| Mapping-space uniqueness and coherence | Extension fibers are contractible | Sections 2.1 and 7 |
| Need for proper-boundary inversion | None; it would exclude invertible identity modifications | Section 10 |

All three questions in the attached note are settled by the proof above.

**[C1]** Timothy Campion, *The Gray tensor product of \((\infty,n)\)-categories*, arXiv:2311.00205v1. Relevant results: Definition 1.2 and Remark 1.13 (suspension); Definition 1.33 (coinductive completion); Corollary 3.5 (Steiner compatibility); Lemma 3.6 (the pushout used in the proof); Corollary 3.15 (monoidal coinductive reflection); Example 4.3 (cube density). [Full text](https://arxiv.org/html/2311.00205v1).

**[C2]** Timothy Campion, *Cubes are dense in \((\infty,\infty)\)-categories*, arXiv:2209.09376v1. Corollary 2.6, following Corollary 2.4. [PDF](https://arxiv.org/pdf/2209.09376).

**[GH]** David Gepner and Hadrian Heine, *Oriented Category Theory*, arXiv:2510.10504v2. Proposition 3.1.7 and Corollary 3.1.8 (tensor-reversing duality and internal homs). The section numbers refer to version 2. [Full text](https://arxiv.org/html/2510.10504v2).

**[AM]** Dimitri Ara and Georges Maltsiniotis, *Join and slices for strict infinity-categories*, arXiv:1607.00668v4, Appendix A, especially Propositions A.3, A.8, A.20, and A.22. [PDF](https://arxiv.org/pdf/1607.00668).

**[ORW]** Viktoriya Ozornova, Martina Rovelli, and Tashi Walde, *Cores and localizations of \((\infty,\infty)\)-categories*, arXiv:2603.11005v2. Remark 2.2; Definition 5.14 and Remark 5.15; Lemma 5.23 and Definition 5.25. [Full text](https://arxiv.org/html/2603.11005v2).

**[AL]** Dimitri Ara and Maxime Lucas, *The folk model category structure on strict omega-categories is monoidal*, arXiv:1909.13564v2. Theorem 2.8 and Section 2.9 give the Steiner generation and tensor facts used above. Proposition 6.10 gives the analogous criterion for strictly invertible cells; it is not being used to identify strict invertibility with the coinductive invertibility in this note. [Full text](https://arxiv.org/html/1909.13564v2).

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified.** Q1, Q2, Q3 all yes, with the full mapping-space statement.

Checked:

1. **Reduction to collapses (5):** in the coinductively complete theory the walking coinductive equivalence is contractible (Ozornova–Rovelli–Walde 2603.11005, Lemma 5.23, Def. 5.25), and suspension preserves cell localizations (hom-wise argument, §2.2). So u_n ≃ q_n : Dⁿ → Dⁿ⁻¹ under Dⁿ.
2. **Colimits of localizations (§2.1)** and the pushout presentation (8): standard, proofs correct.
3. **Campion's Lemma 3.6** (the pushout for □¹ ⊗ ΣC) checked against arXiv 2311.00205v1; Cor. 3.5 and 3.15 and Ex. 4.3 (cube density, with 2209.09376) exist as cited.
4. **Interval theorem, base case:** with vertices (i, j), a_i = i ⊗ e, h_j = e ⊗ j and b : h₁ ∘ a₀ ⇒ a₁ ∘ h₀ (source traverses the second factor first, the stated convention). Collapsing a₀, a₁ leaves two parallel arrows, the pushout with D² gives D², and q₂ collapses b; the composite I ⊗ I → I is the unique map with the right vertex map, i.e. I ⊗ q₁.
5. **Induction step:** the three span maps are localizations; the two whiskered cells h_t ∗₀ a₀, a₁ ∗₀ h_s are inverted by any map inverting a₀, a₁ (whiskering by a 1-cell is a functor on homs, n ≥ 2). Correct.
6. **Arbitrary X (§7):** cube density, tensor preserving colimits in each variable, and the converse via (21) (the top cell of Dᵐ ⊗ Dⁿ⁻¹ in dimension m + n is an identity) give localization at all of S_n(X), not only at cube images.
7. **Q2** by the odd duality (A ⊗ B)^op ≃ B^op ⊗ A^op (Gepner–Heine 2510.10504 Prop. 3.1.7; Ara–Maltsiniotis A.20). **Q3**: basis generators suffice, since a d-cell of a free Steiner category is a pasting of basis cells, and its tensor with τ_n is a pasting of the b ⊗ τ_n (b ∈ B_d) and identities.
8. **§10** (identity modification in Fun^lax(I, BBℕ)) is a correct example that top-atom inversion does not make boundary transformations strong. It corrects the wording of known item 3 of the prompt (the nonstrong modification between strong transformations shows something else), not any rule.

**Consequences.**
- **Conjecture 2.2′ of `invertibility-markings.md` is now a theorem.** For y with hd(y) = m ≥ 1 and β with hd(β) = r ≥ 1 only ps (adjunct inverts c ⊗ τ_r for every positive-dimensional cell c): the adjunct of y ⊗ β sends an atom x ⊗ τ_{m+r} to y♭(x ⊗ τ_m) ⊗ τ_r, and y♭(x ⊗ τ_m) has dimension ≥ m ≥ 1, so β♭ inverts it; by Q1, y ⊗ β is invertible. So (PS-fac) is sound with ps premises (standard 4: the more general rule).
- **B17-m closes:** with X = Dⁿ, the comparison of §10.8 of `limits-free-soundness.md` (Dⁿ ⊗ Dᵏ with the atoms e ⊗ τ_k inverted vs Dⁿ ⊗ ℰᵏ) is an equivalence (Q1 with X = Dⁿ, the map Dⁿ ⊗ (Dᵏ → ℰᵏ)), so the marked syntactic shapes present the localized-weight limit in every dimension.
- No follow-up prompt: the question is closed.
