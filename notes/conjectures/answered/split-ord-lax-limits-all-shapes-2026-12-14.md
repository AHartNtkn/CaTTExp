# Ordinary and split objects under lax limits over every finite computad

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations.*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split of inner composite-crossing laws; admissibility of V + Split and of every subfamily (§10); its algebras (§9).*
- *[C] <https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md>: Researcher Response 1, Part A (the cylinder counterexample).*
- *[O] <https://github.com/AHartNtkn/CaTTExp/blob/e22fc096f836a293ffaaf49a9cae883c2c365479/notes/conjectures/answered/observed-split-limits-2026-12-14.md>: Researcher Response 1 (ord does not imply the family closed under all cut-0 observations; Part D, the class O_∞).*
- *[L] <https://github.com/AHartNtkn/CaTTExp/blob/2dfa3f8c1432638bb3ee339880956a8b1f454a2a/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md>: Researcher Response 1, §3–7 (lax arrow object countermodel, graph classification, higher generators) and §9 (the observation reading ObsSplit).*

## 1. Setting

**Composition.** Reflexive globular sets with partial compositions ∗ₖ of n-cells along k-cells (k < n), in diagrammatic order, strictly associative and unital, with whiskering by lower cells strictly functorial (ω-sesquicategories). For (l+1)-cells F : f ⇒ f′ and G : g ⇒ g′ in interchange position along a k-cell (k < l), the elementary interchanger of the T₁₂ signature [r5] is the (l+2)-cell
```
ι(F, G) : (f ◁ G) ∗ₗ (F ▷ g′)  ⇛  (F ▷ g) ∗ₗ (f′ ◁ G).
```
The signature also has one naturality cell per varying argument (Leibniz-signed), higher cells between routes, and the auxiliary operations of the completion (binary joins h(A, B), lifts W(A, B) of binary globe tensors, H_L, H_R, K, J, shifted joins).

**V** is the least admissible theory on this signature ([r8] Response 1): the forced base (the presentation of [P] §1–2, face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every finite globular pasting diagram Γ, F_V(Γ) is the free V-algebra on Γ, and π₁ : F_V(Γ) → 𝔉(Γ) is the quotient that makes every interchanger along a k-cell with k ≥ 1 an identity (𝔉(Γ) is the free Gray-enriched category on Γ). A **V-algebra** 𝒦 is a model of V: an ω-sesquicategory with the operations of the signature satisfying the equations of V. An algebra map φ : F_V(Γ) → 𝒦 is determined by the images of the generators of Γ.

**Objects of a pasting diagram.** Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ has objects a₀, …, aₙ and homs Γ(aᵢ₋₁, aᵢ) = Θᵢ. An interchanger ι(F, G) along a k-cell with k ≥ 1 is an **inner** crossing; its operands are cells of one hom (aᵢ, aⱼ), and aⱼ is its **landing object**. A *contextual* cell is a cell of F_V(Γ) whiskered by cells of every lower rank, including exterior whiskerings by cells of other homs.

**Split** ([S] §1). For k ≥ 1 and cells in interchange position along a k-cell, the left split Lₖ(F₁, F₂; G) says that ι_k(F₁ ∗ F₂, G) equals the paste of ι_k(F₁, G) and ι_k(F₂, G) with their whiskerings. The right split Rₖ is the mirror law for a composite right input. Split is the set of all of them, in every degree, for every substitution instance (composites of loops included). Both sides of every instance are built from inner crossings, identities, composition and whiskering, so π₁ identifies them with identities.

**Two readings of "Split holds at an object C of a V-algebra 𝒦".**
- **(I), instances.** For every Γ and every φ : F_V(Γ) → 𝒦 with φ(aₙ) = C, φ(u) = φ(v) for every contextual instance u = v of Split landing in aₙ.
- **(II), congruence.** For every Γ and every φ : F_V(Γ) → 𝒦 with φ(aₙ) = C, φ(c) = φ(c′) for every pair of parallel cells c, c′ of a hom (aᵢ, aₙ) of F_V(Γ) that are equal in F_{V+Split}(Γ), where Split is imposed at **every** object of Γ.

(II) implies (I).

**Ordinary objects.** C is *ord* if for every Γ and φ with φ(aₙ) = C, φ sends every contextual letter of a hom (aᵢ, aₙ) whose π₁-image is an identity to an identity, including letters applied to cells not in the image of F_V(Γ) (the saturated reading). An ord object satisfies (I), because both sides of an instance landing in aₙ go to identities.

**Lax limits.** Let D be a diagram in a V-algebra 𝒦 indexed by a finite computad J (generators of any dimension). A lax cone with apex L consists of legs q_v : L → D_v at the vertices and a cone cell λ_α at each generator α of positive dimension k, a (k+1)-cell with the boundary prescribed by the lax-transformation shape. For a cell c of 𝒦(X, L), its **component** at a vertex v is q_v ▷ c, and at a generator α of dimension k it is the cut-0 principal E(c, λ_α) of [P] §1 of bidegree (dim of c's hom degree, k), i.e. the outer cylinder of λ_α against c (for k = 1 the unary cylinder). The cone is **detecting** if parallel cells of every 𝒦(X, L) with equal components at every vertex and every generator are equal. In the evaluation models of [L] §3 and §6 the lax limits are detecting in this sense ([L] §7 shows the vertex and edge components alone do not suffice once J has a 2-generator).

**Two further properties of a cone.** A lax cone with apex L **reflects identities** if a cell of every 𝒦(X, L) is an identity whenever all its components (at every vertex and every generator) are identities, and **reflects invertibility** if a cell is invertible whenever all its components are. A genuine lax limit is one whose universal property is an isomorphism between 𝒦(X, L) and an ω-category of lax cones from X with Gray-shaped transfors, natural in X, under which the components above are the transfor entries.

**Observation readings.** ObsSplit(C) ([L] §9.1): every equation obtained from a contextual Split pair by repeatedly postwhiskering by a global 1-cell or taking the outer unary cylinder E_{p,1}(–, λ) against a global 2-cell, whose final 0-target is C, holds. ObsSplit⁺(C) ([O]): the same, closed also under every cut-0 principal E_{p,q} with global fixed operands and the auxiliary cut-0 letters in their faces.

**What is proved.**
- [L]: the instance reading (I) is not closed under lax limits, even the lax arrow object with invertible comparison; for finite directed graphs closure holds exactly for discrete graphs. ObsSplit ⇒ (I); saturated ord ⇒ ObsSplit; ObsSplit is closed under cones over finite graphs that detect through vertex and edge components.
- [L] §7: for an indexing computad with a 2-generator, vertex and edge components do not detect cells.
- [O]: saturated ord does not imply ObsSplit⁺ (countermodels in degrees 5 and 6, through the auxiliary letters J and K, whose Gray images [P] gives as π K(x, B)₄ = A¹ ⊗ B and π J(x, y)₄ = A¹ ⊗ B¹, built from a face of x). Any face-closed family is cone-closed. A reading P with ord ⇒ P ⇒ (I), closed under all detecting cones, exists iff the least cone-closed class O_∞ containing the ord objects lies in (I).
- A principal E_{p,q}(c, λ) is a tensor atom, so it has identity Gray image when c does. Hence if C_v is ord (iord) at every vertex, every generator component of a cell with identity Gray image is killed (inverted) at its vertex.

Note: if the ord objects are closed under detecting cones (for example under cones that reflect identities), then O_∞ is the class of ord objects, and P = ord satisfies the criterion of [O] trivially. The question below asks for a reading that also contains objects that are not ord.

## 2. Questions

**Q1 (main).** In V-algebras, do genuine lax limits over every finite computad (any marking) reflect identities and invertibility? If not, give the weakest natural hypothesis on a lax limit under which ord (respectively iord, the saturated reading with invertibility in place of identity) is closed under it, and a countermodel without it. In particular: are ord and iord closed under genuine lax limits over every finite computad?

**Q2 (main).** Is there a predicate P on objects of V-algebras with ord ⇒ P ⇒ (I), closed under genuine lax limits over every finite computad and every marking, such that P holds at objects that are not ord? The intended examples are the objects whose homs satisfy all of Split as a congruence and whose cut-0 observations of every Split pair are again equal, for instance every object of an algebra of V + Split ([S] §9: the V-algebras whose interchangers are functorial in each variable). Give the most general such P that can be described (for example, the largest one contained in a natural class), or prove that every such P is contained in ord in some V-algebra.

**Q3 (main).** Is the family of equations generated from Split by postwhiskerings and the cut-0 principals E_{p,q} alone (without the auxiliary letters) implied by saturated ord? It is not refuted by [O], whose countermodels use auxiliaries; the obstacle is that the faces of the higher principals contain auxiliaries.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 and Q2 for indexing computads of dimension 2.

## 3. What counts as a solution

Proofs at the level of [L] §9 and [O], with the face recursions of [P] cited case by case, or explicit countermodels with every equation of V checked.

## 4. Literature

Searched 2026-12-14 with the rounds [L] and [O]. Lax limits in strict ω-categories with the Gray tensor: Ara–Maltsiniotis, arXiv 1607.00668. Oriented ∞-categories: Gepner–Heine, arXiv 2510.10504. No treatment of directed interchange with laws imposed at some objects was found beyond [S], [C], [L], [O].

# Researcher Response 1

## Ordinary and split targets under genuine lax limits

### Resolution of split-ord-lax-limits-all-shapes.md

Date: 2026-12-14.

The three main questions have the following answers. A genuine limit has exactly the meaning given in the question: the incoming hom is isomorphic to the category of cones with standard Gray-shaped transfors, and the specified vertex and principal observations are its entries.

| Question | Answer | Proof |
|---|---|---|
| Q1: identity and invertibility reflection | Yes for positive-dimensional cells of the incoming homs, with strict inverses. | Part A, the transfor entry lemma. |
| Q1: closure of saturated ord and iord | Both are closed under genuine lax limits over every finite computad and every marking. | Part A.5. |
| Q2: a limit-closed reading extending ord and having nonordinary examples | Yes. Write H(C) for “every target B admitting a one-cell B to C satisfies (I)”; take P(C) = ord(C) or H(C). This is the largest reading in the predecessor-stable class specified in Part B. | Part B. |
| Q3: ord implies the principal-only observation family | No. One principal E_{3,4}, followed by one exterior one-whiskering, gives an unequal pair in global degree eight at a saturated ordinary target. | Part C, with a constructor and equation audit. |
| Q4: two-dimensional indexing computads | The positive Q1 and Q2 results apply directly. No fallback restriction is needed. | Parts A–B. |

The Q3 values are identities on different seven-cells. Thus principal annihilation is insufficient to prove the proposed observed equations. The auxiliary operations appear in the mandatory faces of the principal; the observation word itself uses no auxiliary operation.

#### Conventions and scope

A hom n-cell has global degree n+1. Identity reflection and strict inverse reflection for an omega-category concern n greater than zero. This covers every letter tested by ord and iord. A strict inverse means a two-sided inverse for the cell's highest composition. No weak-equivalence or coinductive inverse convention is used.

If “reflection” is instead extended to global one-cells, that extension is false even for a discrete product: the diagonal from a two-element set to its square has identity composites with both projections and is neither an identity nor an isomorphism. Part A.6 records this distinction. It does not affect either closure theorem.

The maximality statement in Q2 is precise: it is a maximum among readings that propagate to every predecessor of a selected nonordinary target. It is not a claim of an unrestricted maximum among all conceivable predicates. The reading includes every target of every V + Split algebra and includes explicitly exhibited nonordinary targets.

The arguments below are proofs relative to the specified V presentation [P] and the established results listed in the question. The programs in the evidence archive check the displayed finite arithmetic, word routes, and tensor tableaux. They are not a formalization of every V-algebra or of either all-dimensional induction.

The labels [P], [S], [C], [O], [L], [r5], and [r8] refer to the exact pinned versions in the submitted problem. Full links appear at the end.

### Part A. Genuine limits reflect identities and strict inverses

#### A.1. The transfor entry lemma

Let \(J\) be a finite computad, let \(D\) be the fixed diagram, and let
\(\operatorname{Cone}_J(X,D)\) be its category of Gray-shaped transfors.
For an \(n\)-transfor \(z\), \(n\geq1\), the entry at a \(k\)-generator
\(\alpha\) has hom degree \(n+k\). Vertices are the case \(k=0\).

**Lemma.**

1. If every generating entry of \(z\) is an identity, then \(z\) is an identity.
2. If every generating entry of \(z\) has a strict inverse, then \(z\) has a strict inverse.

Generating entries means entries at every vertex and every positive-dimensional generator. The lemma concerns the standard transfor boundaries and compositions. Detection only for parallel cells does not, by itself, supply these conclusions.

The Gray tensor descriptions used in the proof are [AM, Appendix A, Lemma A.2, Proposition A.3, and A.18; Appendix B, B.1.4, B.1.15, and B.3.1]. The reflection assertions are proved below from those descriptions.

#### A.2. Identity reflection

Write \(f=s(z)\) and \(g=t(z)\). Induct on the dimension of the indexing generators.

At a vertex \(v\), the identity \(z_v\) has equal source and target, so \(f_v=g_v\).

Suppose the equality and identity assertions have been established on the \((k-1)\)-skeleton. The entry of \(z\) at a composite in that skeleton is a paste of generating entries, with fixed lower whiskerings. It is therefore an identity. For a \(k\)-generator \(\alpha\), all lateral entries in the boundary of \(z_\alpha\) now reduce to identities. The two remaining entries are \(f_\alpha\) and \(g_\alpha\), with their order determined by the tensor sign. Since \(z_\alpha\) is an identity, these two entries are equal.

This reduction concerns the whole pasting diagram. In the tensor of an \(n\)-globe and a \(k\)-globe, its top differential is
\[
\partial(a\otimes b)
 =\partial a\otimes b+(-1)^n a\otimes\partial b.
\]
The lateral terms are the entries indexed by proper faces of \(b\). The same tensor row formula, applied successively below the top row, gives the asserted unit reductions of every lower boundary. There is no cancellation of a noninvertible cell.

Thus \(f=g\) on every generator. Moreover, \(z_\alpha\) is exactly the identity on the corresponding entry of \(f\), for every \(\alpha\). Consequently \(z\) and \(1_f\) have the same boundary and all the same transfor entries. They are equal. For the empty computad the cone category is terminal, so the assertion holds there as well. \(\square\)

#### A.3. The composition prism and its invertible whiskerings

This section establishes the local calculation needed to construct inverse transfors in every dimension.

Let \(a_1,a_2\) be two composable \(n\)-globe generators, with successive \((n-1)\)-faces \(A_0,A_1,A_2\). Let \(b\) be a \(k\)-globe generator, \(k>0\), and put \(d=n+k\). Define
\[
b_-=
\begin{cases}s(b)&n\text{ even},\\t(b)&n\text{ odd},\end{cases}
\qquad
b_+=
\begin{cases}t(b)&n\text{ even},\\s(b)&n\text{ odd}.\end{cases}
\]
The source, middle, and target chains in row \(d-1\) are
\[
\begin{aligned}
S&=A_0\otimes b+(a_1+a_2)\otimes b_-,\\
M&=A_1\otimes b+a_1\otimes b_+ +a_2\otimes b_-,\\
T&=A_2\otimes b+(a_1+a_2)\otimes b_+.
\end{aligned}                                                   \tag{A.1}
\]
They satisfy
\[
M-S=\partial(a_1\otimes b),\qquad
T-M=\partial(a_2\otimes b),\qquad
\partial M=\partial S=\partial T.                              \tag{A.2}
\]

Here is a full-tableau verification, so that (A.2) is not being used as a substitute for actual typing. Let \(\gamma\) be the tensor tableau for the composite \((a_1a_2)\otimes b\). Define two \(d\)-cell tableaux \(U,V\) as follows:

- Below row \(d-1\), use the rows of \(\gamma\).
- In row \(d-1\), use \((S,M)\) for \(U\) and \((M,T)\) for \(V\).
- In row \(d\), put \(a_1\otimes b\) on both sides for \(U\), and \(a_2\otimes b\) on both sides for \(V\).

All coefficients are nonnegative. Equations (A.2) verify the new differential equations. Lower differential equations and the zero-row augmentations are those of \(\gamma\). Thus these are actual cells in the category \(\nu\) of the tensor complex. The complex for two composable globes, and its tensor with a globe, are strong Steiner complexes [AM, A.3 and A.11]. Its category is free on the tensor atoms [AM, Theorem 2.12]. Tableau composition gives
\[
                         U*_{d-1}V=\gamma.                    \tag{A.3}
\]

We also need to know which fixed actions turn a single atom into \(U\) or \(V\). Write \(b_j^\epsilon\) for the degree-\(j\) hemisphere, with \(\epsilon=0\) denoting source and \(\epsilon=1\) target. A term with an out-of-range \(j\) is zero. Put \(u=\langle a_1\otimes b\rangle\). For \(r<d-1\), the tensor row formula gives
\[
\begin{aligned}
U_r^0-u_r^0
 &=a_2\otimes b_{r-n}^{\,n\bmod2},\\
U_r^1-u_r^1
 &=(A_2-A_1)\otimes b_{r-n+1}^{\,n\bmod2}
       +a_2\otimes b_{r-n}^{\,(n+1)\bmod2}.
\end{aligned}                                                   \tag{A.4}
\]
These differences vanish below \(r=n-1\). In row \(d-1\), both differences are \(a_2\otimes b_{k-1}^{\,n\bmod2}\).

For completeness, the fixed actions can be constructed rather than chosen. Starting with \(u\), for \(j=0,\ldots,k-1\), set \(r_j=n+j-1\). Right-whisker at cut \(r_j\) by the cell with:

- top atom \(a_2\otimes b_j^{\,n\bmod2}\);
- source the current \(r_j\)-target;
- target the \(r_j\)-target of \(U\);
- lower rows the already matched lower rows.

Equation (A.4) gives its differential and verifies those endpoints. Its entire tableau has nonnegative rows and the required augmentations. The action preserves every row below \(r_j\) and the source row at \(r_j\), replaces the target row at \(r_j\) by the desired target, and adds the displayed atom to both rows at \(r_j+1\). It changes no higher row. These are exactly the next step of the induction. After the last action the result is \(U\). Dually, \(V\) is obtained from \(\langle a_2\otimes b\rangle\) by left actions whose top atoms are \(a_1\otimes b_j^{\,(n+1)\bmod2}\).

This calculation uses the exact formula
\[
\langle a\otimes b\rangle_r^\epsilon
 =\sum_{i+j=r}
     \langle a\rangle_i^\epsilon
          \otimes
     \langle b\rangle_j^{(i+\epsilon)\bmod2}.                   \tag{A.5}
\]
It checks lower rows as well as the top chain.

Each acting cell has one top atom indexed by a proper face of \(b\). After evaluating a transfor, it is a fixed-whiskered lower entry. If that entry is strictly invertible, so is this acting cell: fixed lower actions preserve its top-composition inverse. Hence each of these actions is a bijection on its correctly typed higher-cell set, with inverse obtained by the inverse acting cell.

The entry \(A_1\otimes b\) is the common gluing face in (A.1). It is not an additional acting cell to be inverted. Thus this argument never requires an inverse of a fixed cone comparison.

After substitution, the \(\alpha\)-entry of the top composite of two \(n\)-transfors has the form
\[
            P_\alpha[z_\alpha]\ ;\ Q_\alpha[y_\alpha],         \tag{A.6}
\]
or the reverse order for the opposite lax convention. Both contexts are given by the fixed actions just described. If all the entries indexed by proper faces of \(\alpha\) are invertible, these contexts act bijectively.

The local tensor computation does not impose a loop-free hypothesis on \(J\). Substitute the attaching boundary of each generator into this free globe calculation. A computad is formed by attaching globes, and the Gray tensor preserves these colimits by its closed structure. The calculation therefore applies to composite boundaries, coincident faces, and cycles in \(J\). Entries on a composite proper face are pastes of the already specified generating entries, so their invertibility follows from invertibility of those entries.

#### A.4. Strict inverse reflection

Suppose all generating entries of \(z:f\to g\) are strictly invertible. Construct a right inverse \(y:g\to f\) by induction on indexing-generator dimension.

At a vertex, put \(y_v=z_v^{-1}\). Suppose all entries below dimension \(k\) have been constructed, are invertible, and make the composite \(z;y\) an identity there. At a \(k\)-generator \(\alpha\), use (A.6). Its two outer boundaries are now those of the identity transfor, because the lower inverse equations have already been established. Define
\[
 y_\alpha
   =Q_\alpha^{-1}\!\left(P_\alpha[z_\alpha]^{-1}\right),          \tag{A.7}
\]
with the corresponding reversed formula if (A.6) is reversed.

The inverse on the right of (A.7) is a top-composition inverse. The inverse on \(Q_\alpha\) is the inverse action described in A.3. Formula (A.7) has exactly the boundary required for the reversed transfor: it reverses the remaining middle boundary of the composition prism and then removes its prescribed flanks. It is invertible because its construction uses inverses and fixed actions on invertible cells.

The well-typed entries extend over the free computad. They satisfy \(z;y=1_f\) at every generator, hence as transfors.

The symmetric construction supplies a left inverse \(x\). Associativity gives
\[
x=x;(z;y)=(x;z);y=y.
\]
Thus \(y\) is a two-sided inverse. The construction concerns the actual cell \(z\), without a choice of expression in primitive operations. This proves the second part of the lemma. \(\square\)

Markings leave the fixed source and target cones unchanged during this construction. If a marking also restricts particular transfor entries to be invertible, (A.7) preserves that restriction. Therefore the lemma applies to every marking in the question.

#### A.5. Application to ord and iord

For a genuine lax limit, use its specified isomorphism
\[
\mathcal K(X,L)\ \cong\ \operatorname{Cone}_J(X,D).
\]
It preserves identities and compositions and sends the observations in the question to the full transfor entries. The lemma proves identity reflection and strict inverse reflection in every positive hom degree.

Now assume every \(D_v\) is saturated ord. Let \(c\) be any letter selected by the saturated ord test at \(L\).

- Its vertex entry is a contextual postwhiskering of \(c\), so it is an identity at \(D_v\).
- Its entry at a positive-dimensional generator is \(E(c,\lambda_\alpha)\). Its universal Gray image is an identity, by the principal tensor rule stated in the question. Saturation permits the actual \(\lambda_\alpha\) and every other actual argument, so ord at the receiving vertex makes this entry an identity.

Identity reflection makes \(c\) an identity. This proves that \(L\) is saturated ord. Replacing “identity” in this argument by “strictly invertible,” and using inverse reflection, proves the saturated iord assertion.

No additional hypothesis on a genuine limit is needed. The argument does not assert that every diagram in every V-algebra has such a limit. It uses the requirement that, along a genuine universal cone, the specified observations really are standard Gray transfor entries with their prescribed boundaries and compositions. An arbitrary V-principal need not satisfy an unguarded mixed subdivision law.

This distinction reconciles the theorem with Part C. There, a principal outside such a universal-cone calculation is an identity whose base retains information in an auxiliary face. It is not a counterexample to the transfor entry lemma.

#### A.6. Degree zero and the meaning of reflection

A hom zero-cell is a global one-cell, not a morphism of that hom category. If the question is read as also requiring reflection of global one-cell identities or isomorphisms, take the ordinary category of finite sets, regarded as a V-algebra with only identity higher cells. Its product cone is a genuine discrete lax limit.

For \(X=\{0,1\}\), the diagonal
\[
\delta:X\longrightarrow X\times X
\]
satisfies \(p_0\delta=p_1\delta=1_X\), but is neither an identity nor invertible. The one-dimensional category, with unique identity higher operations, satisfies every equation of V. This is a counterexample to that global-one-cell reading, not to A.5: every ord/iord-selected letter has positive hom degree.

Accordingly, the reflection theorem is stated in the usual hom-category sense. The closure conclusions hold under either reading of the separate question about global one-cells.

### Part B. A maximal reading with nonordinary examples

Part A proves closure of saturated ordinary targets. The construction below uses that theorem and does not require the principal-only observation implication, which Part C refutes.

Let `I_K(C)` denote the instance reading (I). Define the directed relation

\[
B\preceq_{\mathcal K}C
\quad\Longleftrightarrow\quad
\mathcal K(B,C)_0\ne\varnothing,
\]

that is, there is a global one-cell from `B` to `C`. Identity one-cells make this relation reflexive; composition makes it transitive. Put

\[
H_{\mathcal K}(C)
\quad\Longleftrightarrow\quad
\forall B\preceq_{\mathcal K}C,\ I_{\mathcal K}(B),
\tag{1}
\]

and define

\[
P_{\mathcal K}(C)
\quad\Longleftrightarrow\quad
\operatorname{ord}_{\mathcal K}(C)\ \lor\ H_{\mathcal K}(C).
\tag{2}
\]

#### B.1. Interpretation

\(H_{\mathcal K}(C)\) says precisely that Split holds at every target from which a one-cell reaches `C`. It is the largest class of targets contained in (I) that is closed under taking the domain of an arbitrary one-cell into a selected target.

Equivalently, restrict `K` to all zero-cells `B` with `B≼C` and all cells between those zero-cells. This full restriction is a V-algebra. Then `H_K(C)` says that this full restriction satisfies `V+Split`. Every zero-cell used by a typed contextual Split instance landing at B admits a structural one-cell to B; composing with B to C puts it in this restriction. In the stated string-of-suspensions arities, these one-cells are the successive path composites.

In particular, `H_K(C)` is a sufficient objectwise condition for all Split congruence equations and all defined cut-zero observations ending at `C`: each original Split instance already holds at its initial target in this full restriction, and subsequent operations preserve an established equality. This implication uses ordinary congruence of operations; it does not infer equality from equal Gray images.

#### B.2. Required implications

The implication `ord⇒P` is immediate from (2). Since `C≼C`, (1) implies `I_K(C)`. Together with the given `ord⇒I`, this proves `P⇒I`.

#### B.3. Cone closure

Let a genuine lax cone have apex `L` and every vertex target `D_v` satisfy `P`.

If every `D_v` is ordinary, Q1 proves that `L` is ordinary, so `P(L)`.

Otherwise choose a vertex `v` that is not ordinary. Since it satisfies `P`, it satisfies `H`. Its cone leg is a global one-cell `q_v:L→D_v`. For any `B≼L`, compose a witnessing `B→L` with `q_v`; hence `B≼D_v`. Formula (1) for `D_v` gives `I(B)`. Thus `H(L)`, and again `P(L)`.

For the empty indexing computad, the genuine lax limit has terminal incoming hom omega-categories, so it is ordinary. No marking enters the argument. The proof actually applies to any class of cones under which ordinary targets are closed, and the nonordinary branch does not require detection or universality.

#### B.4. Exact maximality in a natural class

Consider predicates `R` on the zero-cells of a V-algebra with:

1. `ord⊆R⊆I`;
2. if `R(C)` and `C` is not ordinary, then every global one-cell `B→C` has `R(B)`.

Then `R⊆P`. For ordinary `C`, this is automatic. For nonordinary `C` with `R(C)`, condition 2 puts every `B≼C` in `R`, and condition 1 gives `I(B)`. Thus `H(C)`.

Conversely `P` satisfies both conditions: if `P(C)` and `C` is nonordinary, then `H(C)`; transitivity of `≼` implies `H(B)` for every `B≼C`. Hence `P(B)`.

Consequently (2) is the unique largest reading in this stated class. Equivalently it is largest among readings of the form `ord ∪ H`, with `H⊆I` closed under taking domains of incoming one-cells. This is a genuine maximality theorem with a simple algebraic condition, not a claim that the union of arbitrary cone-closed classes is cone-closed. No globally largest unrestricted reading is asserted.

#### B.5. Required nonordinary examples

Every zero-cell of every V+Split algebra satisfies `H`, since every zero-cell satisfies (I). Thus this construction includes the explicit class named in Q2.

For a concrete finite presentation of a nonordinary example, let `Θ=G²∨G²`, the horizontal composite of two two-globes, and let `Γ=ΣΘ`. Denote its global zero-cells by `A,C`. In its one hom from `A` to `C`, write the two generating hom-two-cells as `F:f⇒f′` and `G:g⇒g′`; their global dimension is three. In

\[
\mathcal K=F_{V+\mathrm{Split}}(\Gamma)
\]

the adjacent inner interchanger `ι₁(F,G)` has global dimension four. Its Gray image is an identity. It is nevertheless not an identity in `K`: [S, Researcher Response 1, §2] gives a positive degree-four charge on every proper contextual letter, preserved by every equation of V+Split, whereas identities have charge zero. Both operands here are generating, nonunit cells, so this crossing is proper. Therefore `C` is not ordinary. It satisfies `H` and hence `P` because `K` is a V+Split algebra. This witnesses the strict implication `ord⊊P` across V-algebras without constructing or assuming additional lax limits.

### Part C. The principal-only observation implication is false

#### C.0. Result

Q3 is negative. There is a saturated ordinary target C and a contextual
Split pair u,v such that

\[
E_{3,4}(u,Z)\triangleright p
 =1_{(a,1)}\ne1_{(a,2)}
 =E_{3,4}(v,Z)\triangleright p.
\]

These are global-eight cells. The observation uses one principal and one
final one-whiskering. The two values are identities on different
global-seven bases. The auxiliary operations occur only in the required
faces of the principal.

#### C.1. Earlier shape and count

Use the exact [C, Part A §§2–3] shape

\[
\Delta=\Sigma(\Sigma[2]\vee\Sigma[1]).
\]

Its outer vertices are 0,1. Its one-cells are f_0,f_1,f_2:0→1. Its two-cells
are α_0,α_1,α_2:f_0⇒f_1 and β_0,β_1:f_1⇒f_2. Its three-generators are
F_1:α_0⇒α_1, F_2:α_1⇒α_2, and G:β_0⇒β_1. Let

\[
u=I(F_1F_2,G),\qquad
v=(\text{placed }I(F_1,G))(\text{placed }I(F_2,G)).
\]

More explicitly, define
\[
\begin{aligned}
v_1&=[I(F_1,G)\mid F_2\triangleright\beta_1],\\
v_2&=[F_1\triangleright\beta_0\mid I(F_2,G)],\qquad v=v_1*_3v_2.
\end{aligned}
\]
The brackets denote the displayed fixed global-three suffix or prefix acting on the global-four square at cut two. The product F_1F_2 in u is chronological composition at cut two. Their common global-three source and target are
\[
\begin{aligned}
H_0&=(\alpha_0\triangleleft G)*_2(F_1\triangleright\beta_1)*_2(F_2\triangleright\beta_1),\\
H_2&=(F_1\triangleright\beta_0)*_2(F_2\triangleright\beta_0)*_2(\alpha_2\triangleleft G).
\end{aligned}
\]
Thus u,v are the original parallel left-Split pair before any observation.

In A_0=F_V(Δ), let m be the number of proper global-four square heads in
the collected word. Thus m(u)=1 and m(v)=2. This is the raw head count of
[C, Part A §3], not the product-weight grading of [P]. It is well defined
under all four-equations, additive under every four-composition, and
preserved by fixed lower actions.

We also need conservation across global-five cells:

\[
z:a\Longrightarrow b\text{ in }A_0\quad\Longrightarrow\quad m(a)=m(b).
\tag{1}
\]

The possible proper five-heads on this single outer interval are the
cut-two square δ, cut-one unaries N_L,N_R, and cut-one shifted join h_1.
There is no proper cut-zero operation or five-dimensional input globe.
For δ the two pure four-inputs occur once on both faces. For N_L,N_R the
pure four-input occurs once on both faces, together with one square on
each face. Those squares are either both proper or both units: parallel
three-faces of a four-cell have the same three-generator count. For h_1,
both pure four-inputs occur once on both faces, with one square each;
the same properness test applies. Unit branches reduce to lower cases.
Structural contexts add the same number to both faces, and top
composition telescopes. This proves (1). Some of these head families may
have no proper instance on Δ; including them covers the entire table.

The three-generator count used above is invariant because each proper
four-square permutes the two three-input histories without changing
their generator multiset. In particular, a proper four-cell has
nonidentity three-faces.

#### C.2. Right globe and Gray dimensions

Put A=F_V(Δ∨ΣD^4), on outer vertices 0,1,2. Write Z for the right
hom-degree-four generator, a global-five cell. The right short hom is a
strict four-globe: all higher cells are identities and every new
operation has a unit input. Its proper faces do not provide two
consecutive proper intervals for another operation.

The left Gray hom has degree at most two and the right Gray hom has
degree at most four. Therefore the long Gray hom has degree at most six.
Its global-seven top chains have only bidegree (2,4); every global-eight
cell is an identity. For a base global-seven cell a, let w(a) be the sum
of its (2,4) coefficients. It is nonnegative, additive under seven-
composition, and zero exactly on seven-identities. Fixed lower actions preserve this coordinate under vertex transports. In the strict tensor tableau, a zero top chain has identical immediate faces and is the identity on that common face; conversely an identity has zero top chain. This proves the identity test just used. The dimension bound follows because every tensor basis degree is the sum of its two factor degrees.

#### C.3. The tagged bridge

The [P §1] construction raises the RIGHT input of E_{3,3} to construct
E_{3,4}. Write r for the old moving hom degree and q for the fixed hom degree, reserving p for the later global one-cell. Here r=3 and q=3.
The bridge indices are a=3,4,5,6. They have global output dimensions
5,6,7,8, respectively. The last is the principal E_{3,4}. The two
interior bridges b_5^ε have the Gray top chains

\[
\pi b_5^\epsilon(x,Z)_6=A^\epsilon\otimes Z,
\qquad x:A^0\Rightarrow A^1.
\tag{2}
\]

This is [P §2]'s right-moving formula z_{a-r}^ε⊗v at a-r=2. It uses a
face of x. In contrast, E_{3,4}(x,Z) has top x⊗Z=0 in this Gray base.

Normalize all unit branches first. Assign to old proper global-seven
heads

\[
n(b_5^\epsilon(x,Z))=m(x),\qquad n(g)=0\text{ for every other head }g.
\tag{3}
\]

Only the right-raising declaration E_{3,3}→E_{3,4} is tagged, not a
left-raising bridge with the same numeric index. Both signs receive the
same number. Extend n additively to words and preserve it under fixed
lower actions. If x is an identity, the fixed-unit rule gives the
surviving E_{2,4}, with n=0=m(x); a unit right variation gives an identity.
Every positive tag has w>0, since a proper x has a nonidentity
three-face and Z is proper. The fixed left operand x has hom degree three, below the bridge index five. The hemisphere restriction in [P] therefore retains the whole x as a constructor argument; it does not replace x by its two-face. This is why the displayed assignment can depend on m(x).

#### C.4. Every equation at output seven

By [P §2], unconditional top replacements above degree four are outer
unary subdivisions and transports. A proper tagged bridge does not
participate. Unit equations were normalized before (3), and equality in
lower fields preserves x and m(x).

For a proper tagged bridge, its auxiliary-lift guard is a bare inner
square on the relative hom-degree-two source histories of x and Z.
Both histories are proper. The free-object guard theorem of [P §2]
therefore makes that square nonidentity. The guarded lift equation is
inactive. Every successful free guard is a declared unit specialization.
All other seven-equations compare zero-tag heads in the same structural
contexts. Hence n is well defined on old seven-cells.

#### C.5. Every null output-eight head

All old eight-heads are Gray-null. Their two seven-faces have equal n, as follows. At cut zero, the positive bidegrees of a principal of output eight are exactly (6,1), (5,2), (4,3), (3,4), (2,5), and (1,6). The table also lists every proper interior raising possibility.

| Family | Number on the two seven-faces |
|---|---|
| Positive-cut square, unary, shifted join, seed auxiliary, raising auxiliary | The same pure seven-inputs occur once on both faces; every newly inserted seven-head has positive cut and number zero. Fixed contexts preserve n. |
| Cut-zero E_{6,1} and E_{1,6} | Short-hom pure inputs have no tag; other seven-heads are unaries. Unit branches retain their actual base. |
| Cut-zero E_{5,2}, E_{4,3} | Only left bridges and earlier principals occur as seven-heads, so both numbers are zero. |
| Cut-zero E_{3,4}(x,Z) | Each face has exactly one b_5^ε(x,Z), plus old E_{3,3} principals and lower contexts. Both numbers are m(x). |
| Cut-zero E_{2,5} | The right input is an identity; the unit branch is an identity on the untagged E_{2,4}. |
| LEFT-raising interior b_6^ε, old moving degree r=3, fixed degree q=4 | The old rank-six rows are those of E_{3,4}(x^0,Z), E_{3,4}(x^1,Z), with numbers m(x^0), m(x^1). The moving input is a global-five cell, so (1) equates these numbers. New left bridges have number zero. |
| LEFT-raising interior b_6^ε, old moving degree r=4 or 5, fixed degree q≤4 | A tagged rank-six row occurs only at q=4. Its number is m of a rank-three face of the left input. The two layers have the same such face by globularity, or use (1) at the preceding first raise. For q≤3 no tag occurs. |
| RIGHT-raising interior b_6^ε | Right raises have fixed left degree 2 or 3. An interior a=6 bridge has old moving degree at least 4, hence its new right input has degree at least 5 and is an identity. Its declared unit branch is an identity on the same actual seven-value. The r=3,q=3 case is the principal E_{3,4}, already listed. |
| Right short-hom fixed inputs above hom degree four, and degenerate declarations | Their iterated identity branches reduce to a preceding row or an identity on that same actual row. |
| Input eight-globes | None. |

The signs in the exceptional principal can be read without suppressing the contexts. Write Z^0,Z^1 for the hom-three faces of Z, and let C_a^i be the contexts of [P, §1]. At a=5 the right-raise sign is positive, whereas at a=6 it is negative. The global-seven source and target of E_{3,4}(x,Z) are respectively
\[
\begin{aligned}
D_1&=b_5^-\;C_5^1[E_{3,3}(x,Z^1)],\\
D_0&=C_5^0[E_{3,3}(x,Z^0)]\;b_5^+.
\end{aligned}                                                   \tag{4}
\]
The pads in C_5 have global degree at most six, and the displayed E_{3,3} has number zero. Formula (4) therefore gives exactly m(x) on each seven-face.

The left-raising assertion can be tracked directly in the row recurrence.
Both rank-six rows of E_{3,4}(x,Z) have number m(x). A left raise appends
only untagged left bridges to a selected old row. The first raise
compares m(x^0),m(x^1), equal by (1); later raises select common lower
globular faces. At a=6 the proper interior cases have r<6, so r=3,4,5
are exhaustive. The r=6 bottom is a structural insertion, not a new head.

#### C.6. Ordinary terminal extension and all-algebra verification

Append p:2→C, and let Q be the full free Gray base including p. Keep A
unchanged on 0,1,2. Homs ending C agree with Q through global degree six.
On the full span 0→C, global-seven cells are pairs (a,n), where a is a
base seven-cell, n is a nonnegative integer, and n=0 if w(a)=0. Their
six-faces are the base faces. Seven-composition is base composition and
addition of n. Lower fixed actions preserve n. Above seven there are
only iterated identities. Other homs ending C have only number zero.

These target homs are strict omega-categories: every interchange for the
numbers is commutativity of addition, and associativity and units are
those of addition. The support restriction is preserved by nonnegative
additivity of w. Their projections to Q reflect identities in all degrees.

Postwhiskering by p takes old cells through six to their Gray values and
an old seven-cell a to (πa,n(a)). It takes higher cells to identities on
their actual lower value. Section C.5 is the necessary typing check at
degree eight. Above eight, globularity and the identity-only target
dimensions make the extension automatic. This map preserves all
structural compositions.

Fresh target cut-zero operations on the old left short hom and the
right target short hom take Gray values and number zero at output seven.
Their eight-faces have zero number, and their eight-heads are identities.
At the terminal split with 2→C use the declared unit branches, retaining
the actual transported cell as an identity's base. Positive-cut target
operations take strict values in the target homs. Higher operations use
the resulting identities.

All equations through six hold in the Gray base. At seven, old equations
hold by C.4; fresh equations compare zero-number heads in identical
contexts; unit branches retain the same actual value. There is no
exterior transport equation for the tagged auxiliary. Applying p to an
old guarded equation does not relocate its premise: proper old guards
remain inactive. Fresh guards and equations are evaluated by the Gray values with number zero. Every field of an output-seven constructor has degree strictly below seven. A new seven-cell with a positive number therefore cannot be an operand of such a head. The mixed-principal, triple, and basic-unary-whiskering conclusions use principal or unary heads, all assigned number zero. A positive-number seven-cell can only enter an identical structural context on the two sides, where additivity preserves the equation. At eight and above, actually parallel cells are
equal because they are identities.

This covers arbitrary new cells. Nonzero numbers occur only on the full
span 0→C. No nonidentity span enters 0 or leaves C, so such a cell cannot
be a proper cut-zero argument. It is allowed in positive-cut operations,
already defined strictly.

The projection of the entire algebra to Q preserves every operation.
Every saturated ord-selected letter ending C has identity image in Q;
identity reflection in its target hom makes it an actual identity. Thus
C is saturated ord.

#### C.7. Separation

The two E_{3,4} Gray values agree because πu=πv is the same identity.
Each actual seven-face of E_{3,4}(x,Z)▷p has exactly one tagged b_5 and
therefore number m(x). The two values are consequently the distinct
eight-identities on (a,1) and (a,2). The original Split pair u,v was
parallel, but the observed pair need not be parallel. This distinction is
permitted by the stated observation grammar and is the obstruction.

The same example disproves ord⇒FacePrinSplit of [O, Part C.3], since that family includes the unequal immediate seven-face pair. The closure of ord under genuine limits and the alternative reading P have been proved separately in Parts A and B.

### Part D. Verification and source versions

#### D.1. Executable checks

The evidence archive provides two complete Python programs using the standard library. Run them from its root:

```bash
python3 verify_q1_prisms.py
python3 verify_principal_only_e34.py
```

Both runs pass. Their JSON outputs record the following checks.

| Program | Checks | Scope |
|---|---|---|
| verify_q1_prisms.py | 36 pairs of dimensions with 1 ≤ n,k ≤ 6; 720 complete tableaux; 11,016 hemisphere rows; 252 complete lateral pads; 288 compositions with actual attaching faces checked; 11,484 exact chain equalities. | Verifies the displayed prism and fixed-action recurrences, including all lower rows. |
| verify_principal_only_e34.py | The direct and subdivided Split schedules; all five E33 routes; the signed E34 raising recursion; 625 assignments for each of four short-hom five-head formulas; 27 left-bridge cases under the stated count/globularity hypotheses; 729 decoration associativity and 6,561 interchange cases. | Verifies the finite word and integer calculations used in Part C. |

The all-degree results are the inductions in Parts A and C. The programs do not enumerate all V-algebras. In particular, the hypotheses for the left-bridge count test are proved in C.1 and C.5; assigning equal count variables in a finite check is not a proof of those hypotheses.

The countermodel audit treats every equation family of [P] and arbitrary assignments to the added cells. Its crucial output-eight typing check is separate from the claim that parallel target equations above seven hold automatically. Without that typing check, an identity-only upper extension would not define an algebra.

#### D.2. How the three answers fit together

- Ordinary targets can fail principal-only observation equations because the two observed identities can have different immediate bases.
- A genuine cone supplies standard transfor boundaries and composition, which provide the identity and inverse reflection used in Part A. Arbitrary observations do not supply these extra relations.
- The predicate in Part B uses Split at every predecessor in its nonordinary branch. The initial equality is then already true before any observation is applied. This avoids the failed implication in Q3.

The results answer Q1–Q3 in the scope specified in the submitted questions. No unresolved fallback is used. No minimum possible dimension for a Q3 counterexample, unrestricted largest predicate, or existence theorem for genuine limits in every V-algebra is asserted.

#### D.3. Pinned primary sources

- **[P]** [An explicit all-degree presentation of free higher categories with directed interchange](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md). Researcher Response 1, §§1–2: constructor schemas, signed raising recurrence, Gray atoms, unit branches, and actual-parallelism guards.
- **[L]** [Split objects and lax limits](https://github.com/AHartNtkn/CaTTExp/blob/2dfa3f8c1432638bb3ee339880956a8b1f454a2a/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md). Researcher Response 1, §§3–7 and §9: genuine evaluation models, graph results, and unary observations.
- **[O]** [Observed split limits](https://github.com/AHartNtkn/CaTTExp/blob/e22fc096f836a293ffaaf49a9cae883c2c365479/notes/conjectures/answered/observed-split-limits-2026-12-14.md). Researcher Response 1, Parts A–D: auxiliary countermodels, face closure, and the earlier closure criterion.
- **[S]** [The full inner Split family](https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md). Researcher Response 1, §2 and §9: a positive charge preserved by Split, and the class of V + Split algebras.
- **[C]** [Free-model invertibility, round 5](https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md). Researcher Response 1, Part A, §§2–3: the exact left Split arity and its raw four-head count.
- **[r5]** [Directed interchange in every dimension, round 5](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md). Researcher Response 10: the double seed, right and left raising schemas, and conditional auxiliary-lift equations.
- **[r8]** [The least admissible theory V](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md). Researcher Response 1, “The minimum on pasting diagrams”: the free-object guard specialization result.
- **[AM]** Dimitri Ara and Georges Maltsiniotis, [Joint et tranches pour les ∞-catégories strictes](https://arxiv.org/pdf/1607.00668v4). Theorem 2.12: free generation by tensor atoms; Lemma A.2: complete tensor rows; Proposition A.3 and A.11: the local strong Steiner tensor shapes; A.18: the closed structure; B.1.4 and B.1.15: cylinder boundaries, identities, and compositions; B.3.1: higher transfor interpretation.

The source manifest in the archive records the pinned commits, upstream Git blob hashes, and SHA-256 hashes of the copies used. The submitted problem is also included.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted. Q1, Q2 and Q3 are answered in full; Q4 is not needed.**

- *Scripts.* The evidence zip is in `tools/researcher-checks/split-ord-lax-limits-all-shapes-evidence.zip`. I copied it to a separate run directory and ran both checkers with `python3 -B` from there; both exit 0.
  - `verify_q1_prisms.py`: every row of the Gray composition-prism tableaux and all attaching faces in dimensions 1–6 (the local calculation behind strict inverse reflection, Part A.3).
  - `verify_principal_only_e34.py`: the Split schedules, the five double-seed routes, the signed E₃,₄ raising recurrence and count formulas, and the separation (equal Gray value, unequal actual value, global dimension 8).
  The all-dimensional statements are paper proofs; the scripts check their finite arithmetic only.
- *Q1, checked at argument level.* The transfor entry lemma (A.1–A.4): a cone transfor all of whose generating entries are identities (strict inverses) is an identity (strictly invertible), by induction over the skeleton of the indexing computad using the Gray tensor row formula ∂(a ⊗ b) = ∂a ⊗ b + (−1)ⁿ a ⊗ ∂b. Through the hom-to-cone isomorphism of a genuine lax limit, every ord-selected letter at the apex has vertex entries that are postwhiskerings (identities at ord vertices) and generator entries E(c, λ_α), whose Gray image is an identity, so saturation at the vertex makes them identities. Hence **saturated ord and iord are closed under genuine lax limits over every finite computad and every marking**. The argument is sound as stated; it uses that a genuine limit's observations are the standard transfor entries, which is the stipulation in the question. Reflection is for positive hom degree only; A.6's finite-set diagonal correctly shows the global-one-cell reading would fail, and ord/iord test only positive-degree letters.
- *Q2.* P(C) := ord(C) ∨ H(C), where H(C) says every object B with a 1-cell B → C satisfies (I). ord ⇒ P ⇒ (I) is immediate (C ≼ C). Cone closure: if all vertices are ord, Q1 applies; otherwise some vertex v satisfies H, and composing with the leg L → D_v gives H(L). Maximality (B.4) holds among readings R with ord ⊆ R ⊆ (I) that are closed under domains of 1-cells into non-ordinary targets. Nonordinary example (B.5): every object of a free V + Split algebra satisfies H; the inner interchanger ι₁(F, G) in F_{V+Split}(Σ(G² ∨ G²)) is not an identity by the degree-4 charge of the inner-split answer, so its target object is not ord. I checked the charge citation against `answered/inner-split-family-2026-12-14.md` §2. Note: H is a condition on all predecessors, so it is a semantic, global reading; whether it is the reading a `split` variable should stand for is a design decision.
- *Q3.* Negative. One principal E₃,₄ followed by one exterior 1-whiskering gives identities on two different global 7-cells at a saturated ord target (Part C, constructor and equation audit, separation script). This refines the observed-split-limits answer: there auxiliaries appeared in the observation word, here only in the mandatory faces of the principal.
- *Consequences (S48(c), split-marks thread).* (1) The `ord` and `iord` cases of (O-lim) hold for every finite indexing computad. (2) The `split` case of (O-lim) holds for every shape under the reading P = ord ∨ H, which is strictly weaker than ord and contains every object of every V + Split algebra. (3) Neither ObsSplit⁺ nor its principal-only restriction follows from ord. Adoption, the matching change to `object-marks.md` §10 and the Agda `Spl`/`lim-spl` repair (standard 9) belong to the split-marks thread.
