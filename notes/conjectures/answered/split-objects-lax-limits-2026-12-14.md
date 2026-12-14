# Are objects with split inner interchange closed under lax limits, in algebras of the least theory of directed interchange?

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations.*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split of inner composite-crossing laws; admissibility of V + Split and of every subfamily (§10); its algebras (§9).*
- *[C] <https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md>: Researcher Response 1, Part A (the cylinder counterexample) and Part B (transport closures).*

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

**Lax limits.** Let D be a diagram in 𝒦 indexed by a finite computad (vertices v, edges f : v → w, possibly with higher generators). A *lax cone* with apex L has legs q_v : L → D_v and, for each edge, a 2-cell λ_f : D_f q_v ⇒ q_w (and higher cells for higher generators). For a cell c of a hom 𝒦(X, L) its **components** are the vertex components q_v ▷ c and the edge components cyl(λ_f, c), the naturality (cylinder) cell of λ_f against c. Call the cone **detecting** if two parallel cells of 𝒦(X, L) are equal whenever all their components are equal, for every X. A lax limit, whose universal property is an isomorphism between 𝒦(X, L) and the ω-category of lax cones with Gray-shaped transfors, is detecting. A partially lax cone has some λ_f invertible.

**What is proved.**
- *(ord, iord closed under lax limits.)* With the saturated reading, if every D_v is ord then the apex of a detecting cone is ord. The vertex components of an identity-image letter are padded identity-image cells landing in D_v, and its edge components are cylinders of λ_f against identity-image cells, which are identity-image cells landing in D_w. The same argument works for "every such letter is invertible".
- *(II) is closed under detecting cones*, by the same component argument: equality in F_{V+Split} is a congruence, so q ▷ c = q ▷ c′ and cyl(λ, c) = cyl(λ, c′) hold in F_{V+Split} of the diagram extended by q or λ, and both land in an object satisfying (II).
- *(I) restricted to vertex components.* The vertex step of the same argument works under (I), because q ▷ u = q ▷ v is a contextual instance landing in D_v. So the apex of a detecting cone with no edges (a product) satisfies (I) whenever every D_v does.
- *(Cyl-Split) is false* ([C] Part A). Take Δ = Σ(Σ[2] ∨ Σ[1]) with objects 0, 1, extended by a 2-generator λ : g₀ ⇒ g₁ between two 1-generators 1 → 2. Let u = ι(F₁ ∗ F₂, G) and v = (the paste of ι(F₁, G) and ι(F₂, G)), the two sides of a left split at cut 1 landing at object 1. In F_{V+Split({2})} (Split imposed only on instances landing at 2), the cylinders cyl(λ, u) and cyl(λ, v) are parallel and have equal π₁-image, but an all-degree algebra in which every split at 2 holds separates them, by counting proper inner four-heads in the hom into 1 (1 against 2). The failure is in degree 5, the first possible degree. It persists with left laws only, right laws only, both, and after adding every exterior one-cell transport equation. Imposing Split also at object 1 would make the two cylinders equal by congruence.
- *Admissibility of the selected theories* ([S] §10; [C] Part B). For every set O of objects, V + Split(O) (Split imposed on instances landing in O, closed under the theory's contexts) is admissible in every degree, and so is its exterior transport closure, with decidable equality and reachability of free cells.

The counterexample of [C] is a V-algebra in which object 1 does not satisfy (I) and object 2 does. It is not known whether object 1 there, or some object in some other V-algebra, is the apex of a detecting cone over objects satisfying (I).

**Observation (a reduction).** Let T = F_{V+Split({2})}(Γ′) for the diagram Γ′ = Δ ∨ ΣD¹ of the (Cyl-Split) item, with objects 0, 1, 2. In T, object 2 satisfies (I): an algebra map φ : F_V(Γ) → T with φ(aₙ) = 2 sends a contextual Split instance landing in aₙ to a substitution instance of Split landing in 2, which holds in T. Object 1 does not satisfy (I), since u ≠ v in T ([C] Part A separates their cylinders in a quotient of T). The legs g₀, g₁ : 1 → 2 and λ : g₀ ⇒ g₁ form a lax cone with apex 1 over the identity arrow of 2. Its only nontrivial hom into 1 is T(0, 1), because the hom from 1 to 1 has only identity cells and there is no hom from 2 to 1. So the cone is detecting as soon as the following holds:

(Inj) for parallel cells c ≠ c′ of T(0, 1), at least one of g₀ ▷ c ≠ g₀ ▷ c′, g₁ ▷ c ≠ g₁ ▷ c′, cyl(λ, c) ≠ cyl(λ, c′) holds.

(Inj) would give a negative answer to Q1 for detecting cones over the walking arrow. The pair u, v is consistent with it: their whiskerings agree and their cylinders differ. A genuine lax limit would also need every lax cone to come from a cell, which T does not provide.

## 2. Questions

**Q1 (main).** Is the class of objects satisfying (I) closed under detecting lax cones, in every V-algebra, for every finite indexing computad and every partial marking of the cone cells as invertible? If not, give the exact dividing line: a condition on the indexing shape or the marking (for example, every λ_f invertible, or only discrete shapes) under which closure holds, with a counterexample for every shape outside it. A counterexample should be an explicit V-algebra with a genuine lax limit (an isomorphism 𝒦(X, L) ≅ lax cones), not only a detecting cone. The lax arrow object of an object satisfying (I) (the lax limit of an identity arrow, or of an arrow D_f : D_v → D_w between two such objects) is the first test case.

**Q2 (main).** Under reading (II), does ord imply Split-at-C? That is, if C is ord (saturated reading) in a V-algebra 𝒦, does every φ : F_V(Γ) → 𝒦 with φ(aₙ) = C identify every pair of parallel cells of a hom (aᵢ, aₙ) that are equal in F_{V+Split}(Γ)? Such pairs include cells in which a Split step in an earlier hom, landing at an object that is not C, is carried into the hom into C inside an operand of an outer letter, for example W(u, B) and W(v, B). Give a proof, or a V-algebra with an ord object C and such a pair that it separates.

**Q3 (main, if Q1 is negative).** Is there a reading of "Split holds at C", between (I) and (II), that is satisfied by every ord object, is closed under detecting lax cones, and still implies (I)? If so, give the smallest such reading. If not, give an obstruction.

**Q4 (fallback, only if Q1–Q3 are out of reach).** (Inj) of §1. Q1 for the lax arrow object alone. Q1 with every λ_f invertible. Q2 restricted to cells of degree ≤ 6.

## 3. What counts as a solution

A proof or a countermodel for each main question. Countermodels should be explicit V-algebras, with every equation of V checked. If the check is finite, give a script; if not, give an argument that covers all degrees.

## 4. Literature

Searched 2026-12-14 (ω-sesquicategories, Gray-enriched lax limits, lax arrow objects, interchange laws closed under limits). The Gray tensor and lax transformations of strict ω-categories: Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*, arXiv 1607.00668. Lax limits in oriented ∞-categories: Gepner–Heine, *Oriented category theory*, arXiv 2510.10504; Campion, arXiv 2311.00205. We found no treatment of a theory in which interchange is directed inside homs and laws are imposed only at some objects.

# Researcher Response 1

## Split objects and lax limits

## Status

**This is not a complete resolution of the submitted problem.** It proves a negative answer to the universal closure assertion in Q1, including the requested genuine lax arrow object and the case of invertible cone comparisons. It also gives the exact dividing line for every finite **one-dimensional** indexing computad, with arbitrary edge marking. Q2 in arbitrary degree, the requested unrestricted minimality in Q3, and the classification for higher-dimensional indexing computads remain unresolved here.

The distinction between these results and the remaining questions is material:

| Question | Result in this report |
|---|---|
| Is (I) closed under genuine lax limits? | **No.** Sections 2–5 give an explicit all-degree V-algebra and a genuine lax arrow object. |
| Does making every cone comparison invertible restore closure? | **No.** The same construction uses the walking isomorphism. |
| Exact dividing line for finite directed graphs, including loops and cycles | **Precisely the discrete graphs.** Section 6 gives a genuine counterexample for every graph with an edge and every marking. |
| Exact dividing line for arbitrary higher-dimensional computads | Not established. The stated vertex-and-edge detection convention also needs correction; see Section 7. |
| Q2: ord implies the literal congruence reading (II) | Proved through global degree four, for all Gray-null pairs, and for derivations using Split only under structural operations. The general case is not proved or refuted. |
| Q3: an ordinary-compatible reading closed under detecting cones | Section 9 constructs an observation-generated reading and proves these two properties. Its implication from the literal reading (II), and unrestricted semantic minimality, are not established. |
| Q4 | The arrow and invertible-comparison alternatives are answered negatively. The requested Q2 bound of degree six is not reached. |

All ranks below are identified as **hom ranks** or **global ranks**. A hom n-cell is a global (n+1)-cell. Composition follows the diagrammatic order of the question. Identity and equality mean strict identity and literal equality in the indicated algebra.

The equation check uses the fixed V presentation, including its actual-parallelism premises. It does not impose the full Split family or all-head exterior transport on V.

## 1. Source conventions

Use the following pinned sources from the submitted file:

- **[P]** [The constructor and guard tables](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Researcher Response 1, Sections 1–2.
- **[T]** [The equations through global degree four](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md), Researcher Response, Section 2, equations (7)–(21).
- **[V]** [The specified presentation of V](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md), Researcher Response 1, “The minimum on pasting diagrams.”
- **[S]** [The full inner Split family](https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md), Researcher Response 1.
- **[C]** [The earlier cylinder and target-only counterexamples](https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md), Researcher Response 1, Parts A–B and Appendix I.

The chain-to-category formulas used next are written explicitly. The general relationship between chain complexes and strict omega-categories, and the Gray internal hom, is treated in [Steiner, *Omega-categories and chain complexes*](https://arxiv.org/abs/math/0403237) and [Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes*](https://arxiv.org/abs/1607.00668). The proof here only needs the displayed special cases.

## 2. The two explicit hom omega-categories

### 2.1 The strict abelian omega-category of a chain complex

For a nonnegative chain complex N of abelian groups, let G(N) have n-cells

\[
(a_0,\ldots,a_n),\qquad a_i\in N_i.
\]

The source drops a_n. The target drops a_n and adds d_n(a_n) to a_(n−1). The identity appends zero. For k-composable n-cells u,v, their k-composite has coordinates

\[
(u*_k v)_j=
\begin{cases}
u_j,&j\le k,\\
u_j+v_j,&j>k.
\end{cases}
\]

The equation d²=0 proves globularity. Associativity, units, and strict interchange follow from the corresponding identities for addition. These formulas also give strict inverses for positive-dimensional cells.

Let M be the complex

\[
M_3=\mathbb Z,\qquad M_4=\mathbb Z,\qquad M_5=\mathbb Z,
\qquad d_5=1,\quad d_4=0,
\]

with all other groups and differentials zero. Set Q=G(M).

Thus Q has one cell through hom degree two, hom-three endomorphisms labelled by integers, hom-four endomorphisms labelled by integers at each hom-three cell, and a unique hom-five cell between each parallel pair of hom-four cells. Above hom degree five, only identities are needed. The displayed formulas define every composition.

### 2.2 Its arrow omega-category

Let I be the walking arrow. Choose the right Gray convention in which evaluation is

\[
[I,Q]\otimes I\longrightarrow Q.
\]

Its explicit normalized chain complex is

\[
P_n=M_n\oplus M_n\oplus M_{n+1},
\qquad
d(x,y,h)=(dx,dy,y-x-dh).
\tag{2.1}
\]

Write A=G(P). The endpoint maps p_0,p_1 select x,y. The unnormalized evaluation on the interval edge is (−1)^n h for an active hom-n coordinate. This sign satisfies the tensor differential directly:

\[
d\bigl((-1)^nh\bigr)
=(-1)^{n-1}(y-x-dh)+(-1)^n(y-x).
\]

The nonzero groups and differentials are

\[
\begin{array}{c|c|l}
n&P_n&d_n\\\hline
2&\mathbb Z&0\\
3&\mathbb Z^2\oplus\mathbb Z&(x,y,h)\mapsto y-x\\
4&\mathbb Z^2\oplus\mathbb Z&(r,s,k)\mapsto(0,0,s-r-k)\\
5&\mathbb Z^2&(r,s)\mapsto(r,s,s-r).
\end{array}
\tag{2.2}
\]

In global ranks, a three-cell of A is an integer a. A four-cell with active coordinates (x,y,h) takes a to a+y−x. Its vertex components are x,y; its cylinder against the interval edge has active label −h in the global-five cells of Q.

Two consequences of (2.2) will verify the upper operations:

1. **Relative uniqueness in global degree five.** A five-cell of A is determined by its actual four-source, its actual four-target, and its two vertex projections. If the projections r,s and the increment t in the h-coordinate are prescribed, its remaining coordinate is uniquely k=s−r−t.
2. **Existence and uniqueness in global degree six.** The equality
   \[
   \ker d_4=\{(r,s,s-r):r,s\in\mathbb Z\}=\operatorname{im}d_5
   \]
   and injectivity of d_5 give a unique six-cell on each parallel five-boundary. Higher parallel boundaries have their unique identity fillers.

These statements concern fixed actual boundaries. They do not infer parallelism from equality in a quotient.

## 3. A genuine lax arrow object

Let J be either I or the indiscrete groupoid on two objects. In the latter case its chosen arrow λ:0→1 is strictly invertible.

First construct a Gray-enriched category K₀ with objects X,C,L and homs

| Hom | Strict omega-category |
|---|---|
| K₀(C,C) | 1 |
| K₀(C,L) | 1, with its one object s |
| K₀(L,C) | J, with objects q₀,q₁ and arrow λ |
| K₀(L,L) | [J,J] |
| K₀(X,C) | Q |
| K₀(X,L) | [J,Q] |
| K₀(X,X) | 1 |
| K₀(C,X), K₀(L,X) | Empty |

Composition is evaluation and precomposition. For example, the nontrivial higher actions are

\[
[J,Q]\otimes J\longrightarrow Q,
\qquad
[J,Q]\otimes[J,J]\longrightarrow[J,Q].
\]

The map s inserts a constant diagram. Identities and associativity are substitution identities, checked at a vertex and an edge of J. For J=I, [J,J] is the three-element ordered set of the constant-zero map, the identity map, and the constant-one map. For the groupoid J it is the indiscrete groupoid on the four functions {0,1}→{0,1}.

Since Q is a strict omega-groupoid, restriction identifies [J,Q] with [I,Q]=A in the groupoid case too: the value on the inverse edge is forced by the unit and composition equations. This includes higher transfors.

The cone

\[
q_0,q_1:L\to C,
\qquad \lambda:q_0\Rightarrow q_1
\]

is the lax limit of the identity arrow of C. For the three possible testing objects Y, the required isomorphisms are

\[
\begin{aligned}
K_0(X,L)&=[I,Q],\\
K_0(C,L)&=[I,1],\\
K_0(L,L)&=[I,J].
\end{aligned}
\tag{3.1}
\]

They send a cell to its vertex values and its edge value. They are bijective in every rank and preserve all structural compositions. Naturality follows from the evaluation definition of composition. In the groupoid case all cone comparisons in (3.1) are invertible, and the same isomorphisms represent the marked limit.

For clarity, the relevant actions in the chain coordinates can be written without internal-hom notation. A function f:{0,1}→{0,1} acts by

\[
T_f(x,y,h)=\bigl((x,y)_{f(0)},(x,y)_{f(1)},(f(1)-f(0))h\bigr).
\tag{3.2}
\]

A natural transformation f→g has normalized degree-one action

\[
H_{f,g}(x,y,h)=\bigl((g(0)-f(0))h,(g(1)-f(1))h,0\bigr).
\tag{3.3}
\]

Direct calculation gives dH+Hd=T_g−T_f. The raw tensor action on a hom-n input is (−1)^nH. A second positive action has value zero, because (3.3) has zero edge coordinate. Equations (3.2)–(3.3) specify the higher evaluations used below.

## 4. Changing the inner square, and checking every equation of V

### 4.1 The altered operation

Retain all cells, all structural operations, and all cut-zero operations through global degree five from K₀. Retain every operation with output in a hom ending at C.

In K(X,L)=A, replace the global-four inner square at cut one by

\[
\iota_4(a,b)=(0,0,c(a,b)),
\qquad c(a,b)=ab(a+b).
\tag{4.1}
\]

Its two three-faces are both a+b. This is a valid four-loop because d₃(0,0,c)=0. Its unit branches are correct since c(a,0)=c(0,b)=0.

The constant endomorphisms of J annihilate a∈P₂ and send (x,y,h) to (x,x,0) or (y,y,0). Reversal, when present, sends

\[
a\mapsto-a,\qquad (x,y,h)\mapsto(y,x,-h).
\]

The identity c(−a,−b)=−c(a,b) therefore verifies preservation of the changed square by every exterior one-action. Each qᵢ annihilates its third coordinate. There are no nonidentity arrows into X.

For each positive-cut operation with global output degree five in A, use its declared boundary in the modified four-skeleton and require both endpoint projections to have their strict inner-operation values in Q. The filler exists uniquely by Section 2.2: the endpoints of the two boundary cells agree under p₀,p₁, and the remaining edge increment determines k. This prescription includes declared unit branches; uniqueness makes their simultaneous specializations agree.

At global degrees at least six, assign the unique cell with the prescribed parallel boundary. Section 2.2 proves existence as well as uniqueness. Use the original operations on the homs entirely on C,L. This defines the V signature on every assignment, in every degree.

### 4.2 Structural equations and global degrees at most four

Structural operations are unchanged, so their axioms hold by the additive formulas and substitution.

Every outer three-crossing χ in this model is an identity. A proper outer configuration starting at X has an identity global-two input, because Q and A have no proper global-two cells. A configuration entirely on C,L belongs to an ordinary strict 2-category, where the crossing also has its identity value.

It follows that every correction square in [T] equations (14)–(17), and every restricted split in (20)–(21), has an identity argument. The modification (4.1) is zero on those arguments. The unrestricted low requirement on the changed square is equation (9): exterior one-transport and internal two-whiskering. Exterior transport was checked above; internal two-actions in A are identity actions. Equations (7), (8), (10)–(13), and (18) retain their Gray values.

The cut-zero join factorization is a unit case. No composable pair of outer global-three inputs has both inputs proper: after a positive X-span, the next hom on C,L is an ordinary category. Its correcting square has an identity argument. Thus its declared join value remains the canonical unit value.

This exhausts the structural and degree-four rows of [T] and [P].

### 4.3 The complete output-degree-five inventory

The positive-cut heads in A at this degree are the square at cut two, the two unary naturalities at cut one, and the shifted join at cut one. They have the uniquely prescribed endpoint values from Section 4.1.

For cut-zero heads, the only possible proper principal is the unary E₃₁ on a global-four moving cell and a global-two stationary cell. A proper E₂₂ would require a proper global-three input in a later hom on C,L, which does not exist. The right unary E₁₃ likewise has a unit moving input. The relevant H_L unit branch retains E₃₁. The K,H_R,J branches are identities. Interior raising auxiliaries begin later.

An unchanged E₃₁ still has its declared boundary. Its two faces use the preceding outer unary and pure insertions of the actual moving cell, not an assumption about that cell's expression. The other outer seeds specialize as just listed; their correcting four-square has an identity three-input. Thus none acquires an invalid boundary from (4.1).

### 4.4 Output-degree-five equations ending at C

The following checks cover every family in [P, Section 2]. They are checks on arbitrary actual arguments, including a moving four-cell equal to the new square.

| Equation family | Verification |
|---|---|
| Outer-unary moving subdivision | Evaluation is additive in its moving chain coordinate. |
| Outer-unary stationary subdivision | Equation (3.3) adds along composition of the stationary transformations. |
| The three unary one-transports | Evaluation and substitution associate. Equations (3.2)–(3.3) give the same action on each side. |
| Shifted join | Its positive-cut heads ending at C have their strict identity values. |
| H_L factorization | Its unit right three-input retains the same E₃₁ on each side. Its correcting inner five-head is a unit. |
| K factorization and H_R identity | Both sides specialize to the declared identities. |
| Mixed-principal pastes | Each E₂₂ has a unit argument, so each such top contribution is an identity. |
| Auxiliary atom lifts | J specializes to K; both sides are the same unit branch. |
| Basic-whiskering equation for an outer unary | The structural fixed actions and unary evaluations are unchanged. The lifted atomic paste is their canonical Gray paste on the actual moving value. Additional top mixed principals have a unit argument. No rule replaces the expression of the moving value by its Gray image. |
| Triple-principal equation | At output five a proper triple has relative degrees (2,1,1). The latter two inputs are transformations in ordinary categories. Two successive positive actions on the first input are zero by (3.3), matching the other bracketing. Correction squares have a literal χ argument, hence are units. |
| Vertex cases | These reduce to the already checked transports or the same mixed unit branches. |

The statement about the basic-whiskering row is essential. A cell z=ι₄(a,b) is used as the actual moving argument z. Its evaluation is allowed to be nonzero. The calculation does not assert that the model forgets z's integer coordinate.

### 4.5 Output-degree-five equations ending at L

At a fixed actual boundary, all vertex projections together are injective on five-cells. Their values are checked family by family:

- Positive-cut defining and guarded rows project to strict inner values, with the same pure structural pads.
- Outer-unary rows project to the evaluations and transports just checked at C.
- Mixed principal and auxiliary rows have the unit specializations listed in Section 4.3.
- The triple (2,1,1) row uses unchanged outer evaluations; its low correction squares have an identity χ argument.

Consequently both sides of each actual parallel degree-five V equation have equal projections. Relative injectivity proves equality.

This argument does **not** claim that an arbitrary term has its old K₀ value after endpoint projection. For example, an endpoint of a cylinder on (4.1) can see c(a,b). The proof checks the projected equation families on those actual values.

### 4.6 Every higher degree

In Q and A, every fixed parallel boundary in global degree at least six has exactly one filler. In the ordinary-category homs on C,L, higher parallel cells also have their unique identity values. Thus every actual parallel V equation in those degrees holds. The signature's boundary recursion and the lower checks define all higher heads inductively.

This supplies the all-degree argument required in the question. The finite program accompanying this report verifies the chain and polynomial identities; it is not substituted for this equation-family proof.

## 5. The separating Split instance

Every elementary positive-cut operation in a hom ending at C has its strict identity value. Exterior transport of a changed square through q₀ or q₁ also gives an identity. The same endpoint assertion holds for the degree-five operations prescribed in Section 4.1; higher cases have their unique values. Therefore every contextual Split instance landing at C holds, on arbitrary arguments.

At L, take three global-three loops with labels a₁=a₂=b=1. Then

\[
\begin{aligned}
\iota_4(a_1+a_2,b)&=(0,0,6),\\
\iota_4(a_1,b)\,\iota_4(a_2,b)&=(0,0,4).
\end{aligned}
\tag{5.1}
\]

The fixed whiskerings in the split paste preserve the active h-coordinate and place both squares at the required three-cell boundary, so the second label is 2+2. Both sides are four-loops at the same three-cell 3. They are unequal.

This is an instance admitted by (I): assign the standard finite split arity's three-generators to the displayed loops and its lower generators to their identity boundaries. The problem explicitly includes composite and loop substitutions.

The vertex components of (5.1) agree, while their edge-cylinder labels are −6 and −4. Thus detection of the cone is consistent with the failure of Split: it detects the unequal edge components.

No structural operation or cut-zero cylinder changed from Section 3. Hence the isomorphisms (3.1) remain the genuine lax-limit isomorphisms of the resulting V-algebra K. When J is the walking isomorphism, λ is invertible. This proves both negative arrow cases.

C is **not ord**. Its cylinder on the inner square has identity universal Gray image but a nonzero integer label. Thus this construction does not answer Q2.

## 6. Exact classification for every finite directed graph

### Theorem

Let G be a finite one-dimensional computad, and mark any subset of its edges as requiring invertible cone comparisons. Objects satisfying (I) are closed under all detecting cones of this shape in every V-algebra **if and only if G has no edges**. For every G with an edge, there is an explicit V-algebra in which its marked lax limit is genuine, every diagram vertex satisfies (I), and the apex fails (I).

The empty and other discrete cases follow from the vertex-component argument in the question. The construction for every nondiscrete G follows.

### 6.1 The universal cone 2-category

Write J for the free category of G and S for the marked edge set. For each vertex v, let

\[
W_v=(J/v)[S^{-1}],
\]

where the inverted arrows are the whiskerings of the cone arrows associated to S. More explicitly, a vertex of J/v is a path p:u→v. A generating arrow deletes the first edge of that path and retains the suffix. Each nonempty path has exactly one such parent, so these strings form a tree rooted at id_v, even when G has directed cycles. Inverting selected tree edges leaves a thin category. Its arrows exist precisely when the unique undirected tree path can be traversed in the permitted directions.

Define a strict 2-category B with objects D_v and L by

\[
\begin{aligned}
B(D_u,D_v)&=J(u,v)\quad\text{as a discrete category},\\
B(L,D_v)&=W_v,\\
B(D_u,L)&=\operatorname{Cone}^S_J(J(u,-)),\\
B(L,L)&=\operatorname{Cone}^S_J(W).
\end{aligned}
\tag{6.1}
\]

Here W sends a path to postcomposition on the slice paths; this preserves the chosen inverses. Since J is free, comparisons on generating edges uniquely determine the comparison on a composite path.

The universal cone has q_v=id_v∈W_v and λ_f:f→id_v for f:u→v. Composition in B is substitution. An endocone with v-leg p_v:u_v→v sends a slice path p:u→v to its p-whiskered u-leg, and sends a generating cone arrow to the corresponding whiskered comparison. Invertibility at S makes this well-defined on each W_v. Transformations substitute by the same rule. The identity is the universal cone. Associativity and units hold on paths and generating cone arrows, hence on the entire slice categories.

The cone is a genuine marked lax limit in B: its required hom-to-cone isomorphisms for Y=D_u,L are precisely (6.1), with naturality supplied by substitution.

### 6.2 Adding the test source X

Adjoin X, a terminal endohom at X, and no arrows from B to X. Put K₀(X,D_v)=Q for every v. Every nonempty J-path acts by the zero functor, and every identity path acts by the identity. This is a functor because a nonempty free path cannot equal an identity.

Set K₀(X,L) equal to the marked cone omega-category of this diagram of Q's. Since Q is groupoidal, the marking does not restrict its cells. Its normalized complex is

\[
P^G_n=\bigoplus_{v\in V}M_n\ \oplus\ \bigoplus_{f\in E}M_{n+1},
\qquad
d(x,h)=\left(dx,\left(x_{t(f)}-dh_f\right)_{f\in E}\right).
\tag{6.2}
\]

The missing source term is zero because each generating edge acts by zero. Explicitly,

\[
\begin{array}{c|c|l}
n&P^G_n&d_n\\\hline
2&\mathbb Z^E&0\\
3&\mathbb Z^V\oplus\mathbb Z^E&(x,h)\mapsto(x_{t(f)})_f\\
4&\mathbb Z^V\oplus\mathbb Z^E&(r,k)\mapsto(0,(r_{t(f)}-k_f)_f)\\
5&\mathbb Z^V&s\mapsto(s,(s_{t(f)})_f).
\end{array}
\tag{6.3}
\]

This also displays the lax-limit isomorphism at X: vertex and edge coordinates are exactly the transfor data, with (6.2) expressing their boundary equation.

A five-cell is determined by its actual boundary and all vertex projections. Moreover,

\[
\ker d_4=\{(r,(r_{t(f)})_f):r\in\mathbb Z^V\}
=\operatorname{im}d_5,
\]

and d₅ is injective. Thus the relative-uniqueness and upper-filler arguments of Section 4 apply.

### 6.3 All module actions in coordinates

For an endocone F, let j_F(v)=0 if its v-leg is id_v; otherwise let j_F(v) be the last edge of that path. Set h₀=0 and ε_F(v)=1 if j_F(v)=0, zero otherwise. On every degree of (6.2), F acts by

\[
T_F(x,h)=\left((\epsilon_F(v)x_v)_v,
\left(h_f-h_{j_F(t(f))}\right)_f\right).
\tag{6.4}
\]

Indeed, every slice-tree edge away from the root is followed by a nonempty final path, which acts by zero. The edge incident with the root corresponding to f contributes h_f. Thus the value of a path is determined by its last edge, and F's comparison at f contributes the difference in (6.4).

For a transformation F→F′, its normalized degree-one action is

\[
H_{F,F'}(x,h)=
\left((h_{j_F(v)}-h_{j_{F'}(v)})_v,0\right).
\tag{6.5}
\]

Equations (6.2), (6.4), and (6.5) give

\[
dH_{F,F'}+H_{F,F'}d=T_{F'}-T_F.
\]

A path p∈W_v acts on (x,h) by x_v if p=id_v and by zero otherwise. A morphism p→r has normalized action h_last(p)−h_last(r), with the identity path assigned zero. A strict cone D_u→L sends a Q-coordinate to those vertex coordinates whose selected path is id_u, and gives every edge coordinate zero. Strictness ensures that any such vertex has no incoming edge, so this too is a chain map.

The raw tensor actions multiply these homotopies by (−1)^n on an active hom-n input. Composition of transformations adds the differences in (6.5). Two successive positive transformation actions give zero because their edge coordinates are zero. Composition of the chain maps is substitution of slice paths. These identities verify the Gray action and its associativity in every degree; equivalently, they are the coordinate form of evaluation of cones.

### 6.4 An operation preserved by all endocones

Let E_v be the set of edges ending at v. If E_v={e}, define

\[
\mathcal C_e(a,b)=a_eb_e(a_e+b_e).
\]

If |E_v|≥2, fix distinct i_v,k_v∈E_v and define, for each f∈E_v,

\[
\mathcal C_f(a,b)=
b_f(a_{i_v}-a_{k_v})^2+
a_f(b_{i_v}-b_{k_v})^2.
\tag{6.6}
\]

There are no coordinates to define when E_v is empty. In all cases, C(a,0)=C(0,b)=0.

On the coordinates ending at v, an endocone acts by T_j(a)_f=a_f−a_j, where a₀=0. If E_v has one edge, T_j is the identity or the zero map. If it has at least two, the differences a_i−a_k and b_i−b_k do not change. Consequently

\[
\mathcal C_f(T_ja,T_jb)=\mathcal C_f(a,b)-\mathcal C_j(a,b),
\qquad
\mathcal C(T_ja,T_jb)=T_j\mathcal C(a,b).
\tag{6.7}
\]

Replace the cut-one global-four square in G(P^G) by

\[
\iota_4(a,b)=(0,\mathcal C(a,b)).
\tag{6.8}
\]

Its vertex coordinates are zero, so it is a loop and projects to an identity at every D_v. Equation (6.7) proves exterior transport through every endocone. Transport through a path in W_v is zero. A map D_u→L has zero global-three inputs, so its square transport is also a unit case.

Define positive-cut five-heads by their boundaries and strict vertex projections, retain cut-zero heads through five, and use the unique higher fillers. Every hom of B is an ordinary category, and every X-hom has trivial global-two cells. Thus the complete V verification is exactly the inventory of Section 4 with all vertex projections replacing p₀,p₁. The coordinate formulas (6.4)–(6.5) supply the additivity, subdivision, transport, and triple-action checks used there.

Every D_v satisfies all contextual Split instances. The universal cone is still a genuine marked lax limit because none of its homs, structural operations, or outer cylinder evaluations changed.

### 6.5 Failure for every graph with an edge

Choose a vertex with an incoming edge. In the one-edge case take a₁=a₂=b=e_e. In the other case take a₁=a₂=b=e_i, where i=i_v and all other coordinates, including k_v, are zero. In either case the chosen coordinate of the direct left split is 6 and of the two-square paste is 4.

Thus the apex fails (I). This covers loops, cycles, multiple edges, disconnected graphs, and every prescribed subset of marked comparisons. It proves the theorem for all finite one-dimensional computads.

## 7. Why the higher-dimensional clause needs more components

The report does not extend Section 6 to arbitrary higher generators. There is also a separate problem with the sentence in the attachment that every genuine lax limit is detecting using only its listed vertex and edge components.

Let J be the free walking two-globe, with parallel edges f,g and a two-generator α:f⇒g. Let R be the strict Picard omega-category with chain group Z in hom degree three and zero groups elsewhere. Consider the cone omega-category [J,R] for a constant diagram.

Its zero cone has all entries zero. There are parallel hom-one transfors from this cone to itself whose only nonzero entry is an integer assigned to α. Vertex entries have values in R₁=0 and edge entries in R₂=0. The α-entry has value in R₃=Z, and its boundary is zero. Therefore the integer-0 and integer-1 transfors are unequal while every vertex and every edge component agrees.

This can be placed in a genuine limit example. Use the same evaluation construction as Section 3 with domains 1,J and the additional test target R: homs from the test source to C and L are R and [J,R], hom(L,C)=J, and hom(L,L)=[J,J]. The hom-to-cone isomorphisms are the defining internal-hom evaluations. All operations can retain their Gray values. The exhibited parallel transfors still have equal listed components.

Thus an indexing two-generator can carry transfor data that the listed detection test omits. For higher-dimensional indexing, one must either include components on **every indexing generator**, or restrict attention to those particular cones whose vertex and edge observations really are jointly injective. These are different formulations. The graph theorem does not depend on this issue.

## 8. Q2: proved subcases and the remaining obstruction

### 8.1 Ordinary objects identify parallel Gray-null pairs

Suppose c,c′ are already parallel in F_V(Γ), both land at the object mapped to C, and π₁(c),π₁(c′) are identities. If C is ord, then φ(c)=φ(c′).

Collect c as a chronological path of contextual letters, as in [P, Section 1]. Its Gray top chain is a sum of nonnegative top chains of those letters. A zero sum forces every summand to be zero. In the free Gray tableau a zero top row is an identity on its preceding row. Thus every letter is one selected by ord. Their images compose to the identity on φ(s(c)). The same holds for c′, and their sources agree by original parallelism. This proves the claim. [C, Appendix I] uses the same positivity argument for semantic-inner paths.

No Split hypothesis is needed for this subcase.

### 8.2 Q2 through global degree four

There is no Split equation below global degree four. A higher-rank defining equation has actually parallel sides and imposes no independent lower-rank boundary equality. Hence adding Split changes nothing through degree three. The common positive grading and unit-reflection argument for V and V+Split in [S, Sections 3–5] also prevent a new proper degree-four head from becoming a unit and activating an additional low guarded branch.

At degree four, every generating Split replacement is a positive-cut square versus its pasted squares. Every stored operand of a nonstructural head has rank strictly below the output rank [P, Section 1]. Therefore a degree-four Split replacement cannot be inserted as an operand of another degree-four head. It can only be used under structural composition and fixed actions. After the entire structural context, each changed letter has identity Gray image and lands at C. Ord turns both changed paths into the same identity. Induction on the equality derivation proves Q2 in degree four.

The same proof works in every degree for a Split derivation whose replacements are used only under structural composition and fixed actions.

### 8.3 Why this is not an all-degree proof

An ordinary target does not automatically identify all positive-Gray terms with the same Gray tableau. The target-only examples in [C] explicitly retain distinctions from earlier positive outer heads even under saturated identity selection at the last object.

The outer unary subdivision law removes a Split factor used directly in its moving chronological word: after subdivision, its cylinders on the inner factors have identity Gray image and are killed at C. But this does not settle a Split change in an operand of an earlier positive H_L or another auxiliary, followed by exterior transport or a further cylinder. V does not have unrestricted transport across every head.

Neither the present countermodels nor [C]'s target-only comparison failure provides a counterexample to Q2. Q2 requires witnesses already parallel in the original F_V(Γ). The old cylinder pair becomes parallel after target Split, and the target-only degree-six pair becomes parallel after the target quotient. Those facts are insufficient for the literal quantifier in (II).

In particular, parallel u,v do not generally make E₃₁(u,λ),E₃₁(v,λ) parallel in F_V: their immediate faces retain pure insertions of u and v. The same issue must be checked for the schematic W(u,B),W(v,B) example.

A complete positive answer still needs a theorem controlling arbitrary positive-head dependence on earlier Split-equivalent operands. A complete negative answer needs an original-parallel pair, its full-Split derivation, an all-degree saturated ord target, and a separating assignment. None is supplied here for the general case. The degree-five and degree-six parts of Q2 therefore remain open in this report.

## 9. An observation-generated reading for Q3

### 9.1 Definition

Start with every contextual Split pair (u,v). Generate further pairs by repeatedly applying either of the following to both sides:

1. Postwhiskering by a global one-cell q.
2. The outer unary cylinder against a global two-cell λ.

Require all such equations whose final zero-target is C, on every assignment of their parameters. Call this predicate ObsSplit(C). The equations are equations of the global cell sorts; this definition does not silently require the two original free terms to have equal immediate boundaries before the preceding equations are used.

The empty observation proves ObsSplit⇒(I). Every generated equation is a consequence of the unrestricted, all-object Split congruence. The family is closed under another observation by construction.

### 9.2 Ord implies ObsSplit

Every initial Split side has identity Gray image. Postwhiskering preserves this. A cylinder with identity moving input has its declared identity branch [P, Section 1]. Hence every observed side has identity Gray image.

There is a boundary obligation in concluding that two identity values are equal. Prove it simultaneously by induction on the number of cylinders. With no cylinders, the sides are originally parallel pastes of contextual inner letters, so ord turns them into the same identity. In the signed unary boundary recursion, each differing source or target subexpression is a structural paste of observations with fewer cylinders, or a term on the common original faces. The former agree by induction and the latter agree literally. Thus the two observed top heads have the same actual boundary at C. Ord turns them into identities on that common boundary, proving equality.

The same induction handles fixed whiskerings between cylinders. Saturation is used when a head is evaluated on arbitrary cells introduced by previous evaluations.

### 9.3 Closure under detecting cones

Let every diagram vertex satisfy ObsSplit and let its cone be detecting in the specified vertex-and-edge sense. Prove each observed Split equation at the apex by induction on cylinder count. Its boundaries agree by the lower-count part of the same boundary induction. It is therefore an eligible parallel pair for detection. Each vertex component and edge component is another member of the generated observation family, ending at a diagram vertex. Those equations hold there. Detection proves the desired equality at the apex.

This proof works with every marking and does not require the cone to be a universal limit.

### 9.4 Precisely what is minimal

Obs(Split) is the least **equation family closed under these observations** that includes Split. This is proved by induction on the observation expression: every such family must include the initial pair and then every permitted successive observation.

This is not yet the unrestricted minimality asked for in Q3. Nor does “a consequence of all-object Split” automatically show that literal (II) implies ObsSplit. Literal (II) tests only pairs parallel in F_V before quotienting. An observed pair need not satisfy that restriction. The supplied component proof of closure for (II) needs the same typing issue addressed when it applies a cylinder.

If (II) is strengthened to test all evaluated, actually parallel congruence pairs, this qualification disappears and ObsSplit is an intermediate reading with the proved observation-family minimality. That is a conditional statement about a strengthened definition; it is not a replacement of the submitted definition.

There is also a different, purely class-theoretic meaning of “smallest.” In a fixed algebra, start with Ord∪II and repeatedly add apices of finite detecting cones with vertices already selected. The union over finite stages is the least cone-closed object class containing Ord∪II: a finite cone uses vertices from a common finite stage. However, proving that this class stays within (I) is an additional requirement. The construction alone does not prove it. The orders “fewest equations” and “fewest selected objects” run in opposite directions.

Consequently this section supplies a concrete sufficient reading and a precise syntactic minimality theorem, but does not claim the full literal Q3 is settled.

## 10. Verification and outstanding work

Run the accompanying complete standard-library program with

```sh
python3 verify_split_objects_lax_limits.py
```

It checks d²=0, endpoint and diagonal chain maps, all four interval endomorphism actions, their transformation homotopies and composition identities, the tensor evaluation sign, the exact filler formulas, the normalized cubic and reversal identities, the generic graph rebasing identity, and the witness 6≠4 with edge labels −6≠−4. The JSON output states its scope explicitly.

The full V verification is the all-degree argument in Sections 4 and 6, checked against every equation family in [P]. The universal property is proved in Sections 3 and 6, including evaluation at the proposed limit itself. Neither is claimed to have been formalized in a proof assistant.

The remaining tasks are exactly:

1. Correct or restrict the detection convention for higher-dimensional indexing, then classify all those shapes and markings with genuine limit countermodels where closure fails.
2. Prove or refute Q2 for the original-parallel, saturated-ord formulation. The first unproved degree in this report is five.
3. Prove the implication from literal (II) needed for an intermediate observation reading, and fix the order in which an unrestricted “smallest” reading is sought; alternatively give a counterexample or obstruction to those requirements.

The negative universal answer, the arrow and invertible-comparison countermodels, and the complete finite-graph classification do not depend on resolving these remaining tasks.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial.**
- Q1 is negative. Objects satisfying the instance reading (I) are not closed under lax limits, even for the lax arrow object and even with every cone comparison invertible. For finite directed graphs, closure holds exactly for the discrete ones.
- Q2 is proved through global degree 4 and for Gray-null pairs. It is open from degree 5.
- Q3: a reading ObsSplit is constructed with ord ⇒ ObsSplit ⇒ (I), closed under detecting cones of every shape and marking. Its minimality and its relation to (II) are open.

- *Scripts.* The evidence zip is in `tools/researcher-checks/split-objects-lax-limits-evidence.zip`. I copied it to a separate run directory and ran `python3 -B verify_split_objects_lax_limits.py` (status passed) and `python3 -B verify_package.py` (9 files verified, certificate reproduced) from there; both exit 0. They check the chain and polynomial identities and the separating instance. The all-degree V check (§4) and the universal property (§3, §6) are paper proofs. Independent audits are in `audits/`.
- *Hand check of the separating instance (§§3–5).*
  - The hom Q = G(M) is the strict abelian ω-category of the complex M with M₃ = M₄ = M₅ = ℤ and d₅ = 1.
  - The arrow object is A = G(P), with P_n = M_n ⊕ M_n ⊕ M_{n+1}.
  - The altered inner square is ι₄(a, b) = (0, 0, ab(a + b)). Its unit branches vanish because c(a, 0) = c(0, b) = 0. Reversal is respected because c(−a, −b) = −c(a, b).
  - With a₁ = a₂ = b = 1: ι₄(a₁ + a₂, b) has label 2·1·3 = 6, and the split paste has labels 2 + 2 = 4. So Split fails at L.
  - Every positive-cut operation into C keeps its strict identity value, so (I) holds at C.
  - The lax-limit isomorphisms (3.1) are untouched, because only a cut-1 operation inside K(X, L) changed.
  I checked these computations. I read the degree-5 equation inventory (§4.3–4.5) but did not redo it in full.
- *Q3's ObsSplit (§9).* ObsSplit closes the Split pairs under postwhiskering by global 1-cells and outer unary cylinders against global 2-cells, and requires every resulting equation landing at C.
  - ObsSplit ⇒ (I): the empty observation.
  - ord ⇒ ObsSplit: every observed side has identity Gray image, and an induction on the number of cylinders matches the boundaries.
  - Closure under detecting cones: every component of an observed equation is again observed, ending at a vertex.
  I checked the three arguments at argument level.
- *Consequence for S48(c).*
  - Under (I), `lim-spl` is false for every limit shape with an edge, including pseudo (invertible-comparison) limits. Only products survive.
  - ObsSplit meets the three requirements `object-marks.md` §10 listed: it implies (I), which is what kernel soundness uses; `ord` implies it; and it is closed under (lax) limits. So reading `split` as ObsSplit is a candidate repair, with no open input for those three properties.
  - The unproved items (minimality, (II) ⇒ ObsSplit, higher-dimensional indexing computads) are not needed for that repair.
  - The choice is the split-marks thread's (S48(c)).
- *C in the countermodel is not ord.* The construction does not touch Q2.

No follow-up prompt is written here. Q2 and the minimality question bear on S48 only if the split-marks thread keeps reading (II). That thread decides.
