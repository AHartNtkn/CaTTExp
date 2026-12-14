# Observed split laws: ordinary objects and lax limits over every finite computad

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, available at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations.*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split of inner composite-crossing laws; admissibility of V + Split and of every subfamily (§10); its algebras (§9).*
- *[C] <https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md>: Researcher Response 1, Part A (the cylinder counterexample).*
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

**Observation families.** A *cut-0 observation* of a cell z (the *moving input*) is a cut-0 outer letter of V applied to z with every other operand a global cell of the ambient algebra: the principals E_{p,q}(z, λ) of [P] §1 for every bidegree, and the auxiliary cut-0 letters that occur in their faces (the routes W, f_x, H_L, c_x, b_x, K and the raising bridges of [P] §1–2). Every such letter has, by [P] §2, a declared Gray image that is multilinear in its inputs.
- **ObsSplit(C)** ([L] §9.1): every equation obtained from a contextual Split pair (u, v) by repeatedly applying to both sides a postwhiskering by a global 1-cell or the unary cylinder E_{p,1}(–, λ) against a global 2-cell λ, whose final 0-target is C, holds for every assignment of parameters.
- **ObsSplit⁺(C)**: the same, with every cut-0 observation allowed in place of the unary cylinders.

**What is proved.**
- [L] Q1: the instance reading (I) of Split is not closed under lax limits; the lax arrow object of an (I)-object can fail (I), also with invertible comparison; for finite directed graphs closure holds exactly for discrete graphs.
- [L] §9: ObsSplit ⇒ (I); saturated ord ⇒ ObsSplit (every observed side has identity Gray image; the boundaries agree by induction on the number of cylinders, since the faces of a unary cylinder contain only structural pastes of unary observations with fewer cylinders and terms on common faces); ObsSplit is closed under cones over finite graphs that detect through vertex and edge components.
- ObsSplit⁺ ⇒ (I), by the empty observation. Every observed side of ObsSplit⁺ has identity Gray image when the Split sides do, because each observation letter's Gray image is multilinear and a tensor with an identity is degenerate.
- Known difficulty: for q ≥ 2 the faces of E_{p,q}(z, λ) contain auxiliary letters with z as an operand, and (k−1)-cylinders on the same z, so neither the family of principals alone nor the number of cylinders gives a working induction for the boundary step.

## 2. Questions

**Q1 (main).** In every V-algebra, does saturated ord imply ObsSplit⁺? That is, if C is ord, do the two sides of every ObsSplit⁺ equation landing at C have the same boundary, so that ord sends both to the same identity? Give the induction (for example on the total degree of the fixed operands) with the face recursion of [P] for every observation letter, or a V-algebra with an ord object C and an ObsSplit⁺ equation at C that fails.

**Q2 (main).** Is ObsSplit⁺ closed under detecting lax cones (in the sense of §1) over every finite computad J and every marking of the cone cells as invertible? If the components at higher generators must be taken to be other letters than the cut-0 principals for genuine lax limits in V-algebras, say which, and answer for that choice.

**Q3 (main).** Is ObsSplit⁺ the least family of equations containing Split, closed under postwhiskering and cut-0 observations, and satisfying Q1 and Q2? Is there a weaker reading of "Split holds at C" that implies (I), is implied by ord, and is closed under detecting cones over every finite computad?

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1 and Q2 for indexing computads of dimension ≤ 2 (observations E_{p,1} and E_{p,2} with their faces).

## 3. What counts as a solution

Proofs at the level of [L] §9, with the face recursions of [P] cited case by case, or explicit countermodels with every equation of V checked.

## 4. Literature

Searched 2026-12-14 together with [L]'s round: no treatment of directed interchange with laws imposed at some objects was found beyond [S], [C], [L].

# Researcher Response 1

## Observed split laws: countermodels and cone-closure reductions

## Status

This report does not claim full resolution of every question in the submitted file.

| Question | Result established here |
|---|---|
| Q1: saturated ord implies ObsSplit⁺ | **False.** Part A gives a parallel, unequal pair in global degree five using `J`; Part B gives a counterexample using only the explicitly listed `K` and a raising bridge. |
| Q2: closure of literal ObsSplit⁺ under all stipulated detecting cones | **Not resolved.** Part C proves closure for already-parallel observed pairs, for discrete detecting cones, and for an explicitly face-closed replacement. It identifies the missing step for the literal family. |
| Q3: a least family containing Split, closed under every stated observation and postwhiskering, and satisfying the ord implication | **No such family exists.** Either counterexample is an equation every such family must include. |
| Q3: some weaker reading, without the full observation-closure requirement, lying between ord and (I) and closed under all detecting cones | **Not resolved.** Part D gives an exact finite-cone-closure criterion, rather than asserting a repair without proof. |
| Q4: the ord implication using only fixed degrees at most two and their specified auxiliary faces | **False.** Part B uses `K` followed by `b₄ᵋ` from the raising of `E₃₂` to `E₄₂`, with both fixed operands of hom degree two. The independent detecting-cone clause is not settled. |

The negative result is an obstruction to the proposed reading itself, not merely to an induction proof. In each countermodel there is a saturated ordinary final object and an observed Split equation with **parallel but unequal** values there. The construction supplies every operation of V and checks every equation family. The accompanying programs check the finite Boolean formulas; the all-degree proof is the constructor audit in the text.

## The premise that fails

The attachment states that every auxiliary observation annihilates a moving input with identity Gray image. That assertion disagrees with the specified presentation. For a variation `x:A⁰→A¹`, [P, §1–2] gives

\[
 K(1_A,B)=W(A,B),\qquad
 \operatorname{top}\pi_1 K(x,B)=A^1\otimes B,
\]

and

\[
 \operatorname{top}\pi_1 J(x,y)=A^1\otimes B^1.
\]

These expressions use a face of `x`, not its top-dimensional chain. An identity Gray image for `x` therefore does not force an identity Gray image for `K(x,B)` or `J(x,y)`. Principal tensor atoms have the stated annihilation property; the cited auxiliaries do not have it in every operand position.

The report uses the actual presentation [P]. It does not add the incorrect annihilation statement as a new axiom. Part B avoids any ambiguity caused by the parenthetical observation list omitting `J`: both `K` and raising bridges are explicitly named there.

## Notation and proof conventions

All cell dimensions called *global* include the suspension shift. At cut zero, a hom-degree `p` input has global degree `p+1`. The output of a principal `E_{p,q}` has global degree `p+q+1`. A raising bridge with hom row index `a` has global degree `a+2`.

All Gray coordinates below are nonnegative top-chain coefficients in the free Gray category on the displayed finite diagram. Their addition under structural composition is the tableau rule of [P]. A positive-cut operation has identity Gray value. The upper constructions use uniqueness for a **specified base cell and specified actual boundary**; they never infer actual parallelism merely from equal Gray images.

The sections within Parts A and B retain local numbering. References such as “Section 3” in a part refer to that part.

---

## Part A. The global-degree-five countermodel

## Scope

This part uses the reading that allows every auxiliary in the faces of the principals. In [P, §1], the route `D=c_x b_x J f_y` is a row of `E₃₃`, so that reading includes `J`. If the parenthetical list in the attachment was intended to exclude `J`, use the independent countermodel in Part B instead.

## 1. Identity-image claim is false for auxiliary observations

[P, §1] has the unit branches `K(1_A,B)=W(A,B)` and `J(1_A,y)=(yW);H_R`, with the specified placements. [P, §2], and [r5, Response 10], give the Gray top chains

\[
 \pi K(x,B)_4=A^1\otimes B,
 \qquad \pi J(x,y)_4=A^1\otimes B^1.
\]

These chains do not use the top chain of the variation `x`. Thus a Gray-null `x` does not force either auxiliary to have identity Gray image. This contradicts the attachment's assertion that every allowed auxiliary is multilinear in the top chain of every displayed argument.

For `K`, the null `E_32` can force equality with a common `W`. For `J`, the null `G` only forces equality after composition with `f_y`; cancellation is unavailable. The countermodel implements this distinction.

## 2. Exact left shape and split pair

Use [C, Part A, §§2–3]:

\[
 \Delta=\Sigma(\Sigma[2]\vee\Sigma[1]).
\]

Its outer vertices are `0,1`; its one-generators are `f_0,f_1,f_2:0→1`. Its higher generators are

\[
\begin{aligned}
 &\alpha_0,\alpha_1,\alpha_2:f_0\Rightarrow f_1,
 &&F_1:\alpha_0\Rrightarrow\alpha_1,
 &&F_2:\alpha_1\Rrightarrow\alpha_2,\\
 &\beta_0,\beta_1:f_1\Rightarrow f_2,
 &&G:\beta_0\Rrightarrow\beta_1.
\end{aligned}
\]

Let `I` be the cut-one inner square. Put

\[
 u=I(F_1F_2,G),\qquad v=v_1v_2,
\]

where `v_1` is `I(F_1,G)` with fixed suffix `F_2 ▷ β_1`, and `v_2` is `I(F_2,G)` with fixed prefix `F_1 ▷ β_0`. Their common source and target are

\[
\begin{aligned}
 H_0&=(\alpha_0\triangleleft G)(F_1\triangleright\beta_1)(F_2\triangleright\beta_1),\\
 H_2&=(F_1\triangleright\beta_0)(F_2\triangleright\beta_0)(\alpha_2\triangleleft G).
\end{aligned}
\]

The count `m(x)` of proper four-heads on this left short hom is well-defined and additive under every four-composition; fixed lower actions preserve it. [C, Part A, §3] checks every relevant degree-four relation. In particular `m(u)=1`, `m(v)=2`.

Append a suspended 3-globe on `1→2`, with global four-generator `y:B^0→B^1`. Keep the full algebra `A=F_V(Δ∨ΣD³)` on `0,1,2`; then add the final one-generator `p:2→C`. There are no backward homs and the diagonal hom at the new vertex is terminal. The tested observed equation is

\[
 J(u,y)\triangleright p=J(v,y)\triangleright p. \tag{*}
\]

The left Gray hom has hom degree at most two, so every left global four- or five-cell is Gray-null. The right free `V` hom is exactly a strict 3-globe in hom degrees: no two proper cells can compose at any cut, since the two faces at each rank are distinct. Every higher constructor therefore has a unit argument. In particular every right global five-cell is an identity.

## 3. Coordinate facts in the Gray base

Take the full free Gray base on `Δ ∨ ΣD³ ∨ [1]`, retaining all four outer vertices. The long hom has tensor factor degrees at most two and three. Thus global five-cells have only top bidegrees `(2,2)` and `(1,3)`; global six-cells have only `(2,3)`; every base cell above global six is an identity.

For a base five-cell `a`, let `w(a)` be the total coefficient of bidegree `(2,2)`, and `t(a)` the total coefficient of bidegree `(1,3)`. They are nonnegative and additive. Appending the vertex factor for `p` preserves them.

The five-heads have these relevant chains:

| Head | Chain |
|---|---|
| `W(A,B)` | `A⊗B`, bidegree `(2,2)` |
| `K(x,B)` | `A^1⊗B`, bidegree `(2,2)` |
| `J(x,y)` | `A^1⊗B^1`, bidegree `(2,2)` |
| `a_y,f_y` | `α_0⊗y, α_1⊗y`, bidegree `(1,3)` |
| `c_x,H_L` | zero on this prefix because every left global four-cell is Gray-null |
| `f_x,b_x,b_y,c_y,H_R,s` | zero |

If `J(x,y)` is proper, its left three-face is nonidentity. Its two-dimensional boundary `α_1` is then nonidentity: a nonidentity three-path in this left free hom is a nonempty path of the generators `F_1,F_2,G`. Therefore a proper `y` makes the adjacent `f_y` have `t>0`.

## 4. Boolean lifting construction

In the long hom ending at `C`, lift a base global five-cell `a` to `(a,e)`, with `e∈{0,1}` and `e=1` permitted only if `w(a)>0` and `t(a)=0`. All other target homs have zero bit. Through degree four use the base unchanged. Every five-composition is the base composite with the bit

\[
 e_{\rm result}=
 \begin{cases}
 0,&t(\text{base composite})>0,\\
 e_1\lor e_2,&t(\text{base composite})=0.
 \end{cases} \tag{1}
\]

The total nonnegative `t` is independent of bracketing. Hence associativity and interchange follow: either a positive `t` erases all bits, or the result is the OR of exactly the same input bits. Lower fixed actions preserve the bit and its support condition.

At degree six, lift each nonidentity base six-cell uniquely for every pair of parallel actual five-faces over its base faces. Lift a base identity only to actual identities. Above six use unique lifts for prescribed base and actual boundary. Two parallel six-cells with the same base already have the same actual five-boundary and are equal, so identity bases at higher ranks automatically have identity lifts. Composition of upper lifts is the lift of the composite base with the composite actual boundaries. Nonnegative top chains imply that a composite base has identity top chain only when all its active base factors do; their lifts are actual identities. Thus the identity-only restriction is preserved by composition. Equality of the base and actual boundary then proves associativity and interchange by uniqueness. This gives strict omega-categories as target homs. Their projections to the Gray base reflect identities in every degree.

Map old proper `J(x,y)` heads to bit `[m(x)=1]` (or alternatively `m(x) mod 2`); evaluate unit branches first. Every other old five-head has bit zero. Fold a word by (1). Every tagged `J` contributes a positive `(2,2)` chain, so the support condition holds.

This map is well-defined on old five-cells. A proper `J` has no applicable top auxiliary equation in the old free hom: its guard is a proper inner square. [P, §2]'s free-object conservativity reduces every successful guard to its declared unit specialization. The remaining five-equations use unary and other zero-bit heads, possibly with common five-contexts. Their base tableaus agree, so erasure by `t` agrees. Lower-field equality preserves the actual `x` and `m(x)`.

## 5. Exhaustive null six-head audit

The following audit is the key existence check for the lifted old six-heads. A nonidentity base six-head always has its lift. A base-null one needs equal actual five-faces.

| Family in global output six | Bit comparison when its Gray image is an identity |
|---|---|
| Every positive-cut square, unary, shifted join and shifted seed auxiliary | The same pure global five-inputs appear on the two faces, with the same multiplicities, under fixed lower actions. All other inserted five-heads are positive-cut and have bit zero. Both faces have the same base and total `t`; their ORs are identical. This permits arbitrary old long-hom five-inputs, including tagged `J` values. |
| Cut-zero unaries `E_41,E_14` | The moving five-input is in a short hom. On the left it has no `J` and bit zero; on the right it is an identity. The remaining five-factors are preceding unary heads. All bits are zero. |
| `E_32` | Its two routes are `W,f_x,H_L` and `c_x,b_x,K`. Neither has a `J`. Both bits are zero. Its top is always null here because the left four-input is Gray-null. |
| `E_23` | Its routes are `a_y,b_y,c_y,W` and `W,H_R,f_y`; again no `J`. The top is positive when both the left three-input and right variation are proper. Null unit branches also have zero bits. |
| `G:L→D` | This top is null on the entire prefix because it is `x⊗B^1`. The route `D=c_x b_x J f_y` erases the bit of each proper `J` by the positive `t` of `f_y`. The route `L=W H_R f_y s f_x H_L` has bit zero. If `y` is an identity, the unit rule replaces `J` by `K`, with bit zero. |
| `H:R→D` | Its top is `A^1⊗y`. It is positive when `A^1` and `y` are proper. If `y` is an identity, the declared branch is `H=1`. If `A^1` is an identity, there is no proper left variation and no proper tagged `J`. Thus every null case has equal bits. |
| Interior raising bridges | In output six, necessarily old moving degree `p=3` and bridge index `a=4`. A right moving global five-input is an identity, so its bridges are unit branches. For a left moving input, the stored fixed right degree is at most four after hemisphere restriction. A degree-four fixed input in this right short hom is an identity, and its unit specialization retains a degree-three row or an identity. At fixed degree two the old rank-four rows are the `E_32` routes, with no `J`. At fixed degree three they are the `E_33` rows `P,D`; every `J` in `D` is followed by `f_y`, which erases its bit. Unit right branches reduce to the degree-two case. The pure five-input from the left short hom has bit zero. |
| Six-dimensional input globes | There are none. |

This table uses the actual signed row recursion: in a bridge, the face context adds only the preceding pure bridge and the old rank-four row. It does not require any undeclared transport of `J` across a head. In the `G` row, erasure realizes the equation `J_0 f_y=J_1 f_y` without the invalid inference `J_0=J_1`.

## 6. All-algebra verification and saturation

Keep the old prefix. Add the strict target homs just described. Right action by `p` is the lift of the old prefix; other structural actions use the Gray base and (1). No nonidentity outer span enters vertex `0`, and no span leaves `C`. Thus a positive bit, which exists only on `0→C`, cannot enter a proper outer binary operation.

Fresh target heads at cut zero use the two short intervals `0→1`, `1→C`, whose five-inputs have zero bit. Give their output-five heads bit zero. Their output-six faces therefore have zero bit, so a null base value has an identity lift. The only other possible outer split ends with terminal `2→C`; apply its declared unit values, retaining the actual transported input when an identity is based on it. Positive-cut target operations take their strict identity values. Higher operations have the unique lifts.

All equations through degree four hold in the Gray base. In degree five, every fresh head has bit zero. A proper transported old `J` is the sole exceptional head, and the presentation has no exterior `J` transport. Its old guard is still a proper earlier inner square: acting on a guarded equation does not move its premise to `C`. Successful old guards are unit branches and have bit zero. All other five-equations compare zero-bit heads in identical five-contexts, with equal base tableaus. From degree six upward, actual parallel terms with the same base and boundary have exactly one lift, so every applicable equation holds automatically. This checks arbitrary assignments, including new decorated cells.

The projection to the full Gray base preserves every signature operation. In each hom ending at `C` it reflects identities. Every letter selected by saturated ord maps to an identity in any Gray receiving algebra, in particular in this base. Identity reflection makes its actual value an identity. Therefore `C` is saturated ord.

Finally, `J(u,y)` and `J(v,y)` have the same Gray base `a`, with `w(a)>0,t(a)=0`. Their final actions are `(a,1)` and `(a,0)`, because `m(u)=1,m(v)=2`. Their actual four-boundaries agree because the target hom agrees with Gray through degree four. They are distinct five-cells. Hence (*) fails.

## Consequences and limits

On the full auxiliary reading, Q1 is negative. Every equation family containing Split and closed under all these observations and postwhiskering includes (*), so none of those families can be implied by saturated ord. Thus no equation family retaining the stipulated observation closure can satisfy Q1, irrespective of its behavior under cones.

The construction does not refute a principals-only family or the smaller family generated by unary and fixed-degree-two observations. Q2, and any alternative weaker reading not required to close under `J`, require separate analysis.

---

## Part B. Countermodel with fixed hom degree two

## 1. Inputs and observed equation

Use `Δ=Σ(Σ[2]∨Σ[1])`, with the split pair `u=I(F_1F_2,G)`, `v` its two-square paste, exactly as in [C, Part A, §§2–3]. Both are global four-cells `H_0→H_2`. Their Gray images are identities. The well-defined count `m` of proper inner four-heads gives `m(u)=1,m(v)=2`.

Append two suspended 2-globes with global three-generators `B,M`, then a final arrow `p:3→C`. Keep `A=F_V(Δ∨ΣD²_B∨ΣD²_M)` on the old outer vertices `0,1,2,3`. The displayed diagrams are its consecutive outer summands; the three Gray hom factors are `Θ=Σ[2]∨Σ[1]`, `D²_B`, and `D²_M`. There are no backward homs, and the new final diagonal hom is terminal. The last two short homs are strict 2-globes in hom degrees, and have no nonidentity global four- or higher cells.

First apply `K(-,B)` to obtain global five-cells `z_u=K(u,B)` and `z_v=K(v,B)`. Their equal Gray top chain has positive bidegree `(2,2)` in the first two factors.

For a global five-cell `z:x^0→x^1`, let

\[
 A^\epsilon(z,M)=b_4^\epsilon(z,M)
\]

be the interior bridge in [P, §1] for raising `E_32` to `E_42`: the old moving degree is `p=3`, the fixed degree is `q=2`, and the bridge index is `a=4`. Its global output degree is six. Its Gray top atom is `z⊗M_1^{ε xor 1}`. The observed equation is

\[
 A^\epsilon(K(u,B),M)\triangleright p
 =A^\epsilon(K(v,B),M)\triangleright p. \tag{1}
\]

Both auxiliary operations are explicitly in the submitted observation list. Both fixed operands have hom degree two.

## 2. Gray coordinates and target flags

Take the full free Gray base `Q` on the five-vertex diagram, including `p`. The three nonterminal factors have maximal hom degrees two, two, two. Global six-cells have top multidegrees `(2,2,1)`, `(2,1,2)`, `(1,2,2)`. Global seven-cells have only `(2,2,2)`. Every higher base cell is an identity.

For a base six-cell `a`, define nonnegative additive coordinates

\[
 W(a)=\sum_{(2,2,1)}a,\qquad
 T(a)=\sum_{(2,1,2)}a+\sum_{(1,2,2)}a.
\]

The final homs agree with `Q` through degree five. A base six-cell `a` in the full long hom ending at `C` lifts to `(a,e)`, where `e∈{0,1}` and `e=1` is permitted only if `W(a)>0,T(a)=0`. Other target homs have zero bit. Compose by base composition and Boolean OR when total `T=0`; give bit zero when total `T>0`. Lower fixed actions add no top chain and retain the bit. Nonnegativity proves associativity and strict interchange: the total `T` either erases every bit, or the result is the OR of the same inputs.

For each nonidentity base seven-cell, put one lift on every prescribed pair of parallel actual six-faces over its base faces. A base identity has only actual identity lifts. Higher lifts are unique over the base and actual boundary. Two parallel seven-cells with the same base already have the same actual six-boundary and hence are equal, so identity base cells in higher dimensions have identity lifts. Define upper composition by composing the base and actual boundaries and taking the unique lift. A composite base has zero top chain only when all its active base factors have zero top chain, by nonnegativity. Their lifts are actual identities, so the restricted identity-base case exists. Uniqueness with the same base and actual boundary then proves associativity and interchange. These are strict omega-categories, and their projections reflect identities in all degrees.

## 3. A five-cell invariant in the first two factors

For a five-cell `z` in the old prefix ending at `2`, define `h(z)` to be the OR over its unit-normalized contextual word of the test

\[
 [\text{proper head }K(x,B')\text{ with }m(x)=1].
\]

This is well-defined. A proper `K` has no active top factorization in the free algebra: [r5, Response 8, the checks after the mixed seed tables] says its guard exchanges the proper `t_0` and the proper variation and is nonidentity. [P, §2] reduces successful free guards to declared unit specializations. No remaining top five-equation changes a proper `K`: the unconditional higher equations involve unary heads. Lower-field equality preserves `x` and `m(x)`; fixed lower actions preserve the count. Thus `h` is additive by OR and invariant under fixed lower actions. In particular

\[
 h(K(u,B))=1,\qquad h(K(v,B))=0.
\]

Every `K` counted by `h` has positive Gray five-chain `(2,2)`, so `h(z)=1` implies that chain is nonzero.

### Nonzero five-chain forces nonzero four-faces

There is an exact chain proof for arbitrary composite inputs. Write the nonzero hom-degree-four top chain of a five-cell of the first two factors as `c⊗B`, where `c` is a nonzero nonnegative sum of the degree-two basis elements in the left factor. The right 2-globe has distinct degree-one basis faces `b_0,b_1`. The tensor differential is

\[
 d(c\otimes B)=dc\otimes B+c\otimes b_1-c\otimes b_0.
\]

The `(2,1)` summands cannot cancel with the `(1,2)` summand `dc⊗B`. The tableau equation `t_3−s_3=d(c⊗B)`, together with nonnegativity of both rows, forces `s_3≥c⊗b_0` and `t_3≥c⊗b_1` on the respective basis coefficients. Thus both immediate four-faces have strictly positive `(2,1)` chain. This proof applies directly to every composite five-cell and does not require selecting a first positive head.

Consequently, for proper `M`, each of

\[
 E_{3,2}(s z,M),\qquad E_{3,2}(t z,M)
\]

has a strictly positive `(2,1,2)` summand, and hence positive erasing coordinate `T`, whenever `z` has nonzero Gray five-chain.

## 4. Old six-head assignment

Give a proper old `b_4^ε(z,M)` head at the split `first two factors | third factor` the bit `h(z)`. Every other old six-head has bit zero. Normalize unit branches first: a unit fixed argument reduces this bridge to its declared unary or identity value, with bit zero. Fold words by the erasing composition rule.

The assigned bit is legal because a counted `K` in `z` gives positive `(2,2)`, and the proper face `M_1` gives positive `(2,2,1)` for the bridge. The bit assignment is well-defined on old six-cells. Proper raising auxiliaries have inactive free atom-lift guards. Other six-equations use principal or unary heads with zero bit, except for common external contexts. Lower operand equality preserves `h`; equal base tableaus preserve `T`.

## 5. Critical null seven-bridge

Every old global six-cell `Z:z^0→z^1` of the first two factors is Gray-null, since those two factors have maximal hom tensor degree four. Raise `E_42` to `E_52`, so old moving degree `p=4` and interior bridge index `a=5`. The new seven-bridge has top chain `Z⊗M_1=0`.

By the actual row recursion in [P, §1], its six-faces are fixed contexts on the rank-five rows of `E_42(z^i,M)`. Each such row consists of one of

\[
 E_{3,2}(s z^i,M)\ ;\ b_4^+(z^i,M),
 \qquad
 b_4^-(z^i,M)\ ;\ E_{3,2}(t z^i,M), \tag{2}
\]

with the displayed signs, lower actions, and order. The additional pure insertion of `Z` has bit zero, since it belongs to the first two factors.

The two `z^i` have the same Gray five-cell. If its top chain is zero, both `h(z^i)` are zero. If nonzero, the `E_32` factor in each route (2) has positive `T` by Section 3 and erases every bit of the `b_4`. Thus both actual six-faces of this null seven-bridge have the same bit. No cancellation is used.

## 6. Complete remaining null seven-head audit

This exhausts the output-seven schemas of [P, §1] on this prefix.

| Family | Null boundary-bit check |
|---|---|
| Every positive-cut square, unary, shifted join, shifted seed and raising auxiliary | The same pure six-inputs occur on both faces with the same multiplicities. Newly inserted six-heads have positive cut and bit zero. The Gray faces, and hence total `T`, agree. The ORs agree, including for tagged long-hom six-inputs. |
| Cut-zero `E_51` and its right version | The moving six-input belongs to a proper shorter hom, where there is no tagged full-span head. Other six-factors are unary heads. Every bit is zero. |
| Cut-zero `E_42(z,M)` at the distinguished split | If `z,M` have positive top chains, its seven-chain `(2,2,2)` is positive. If `z` is Gray-null, every tagged bridge has zero bit. If `M` is an identity, the bridges reduce to zero-bit unaries or identities. |
| Cut-zero `E_33` at either split | Its six-face heads are `G,H,E_32,E_23` and positional comparisons, never the distinguished `b_4`. Bits are zero. |
| Cut-zero `E_24,E_15` and operations at `first factor | last two factors` | Their face recursions retain that outer split and cannot introduce a proper head at `first two factors | third factor`. A shorter-interval head with exterior lower padding also has bit zero. |
| Interior bridge with old moving degree four and index five at the distinguished split | Section 5 applies. |
| Interior bridge with old moving degree three and index five | At the distinguished split, proper fixed inputs have hom degree at most two. Index five is then the top `E_42` case. Higher stored fixed degrees are identities; their unit branch either retains the preceding principal, whose positive case is not null, or is an identity on the same lower bridge on both faces. Proper interior cases occur only at the other split. |
| Right-moving interior bridge at the distinguished split | The moving higher input lies in a strict 2-globe and is an identity. Its unit specialization gives the same actual value on both faces. |
| Input seven-globes | There are none. |

The partition assertion concerns actual constructors, not a decomposition of a Gray tableau. A fresh head on `0→1 | 1→3` only uses operand faces on those intervals, pure actions, or heads with that same split. Substitution preserves endpoints. It cannot create a literal proper `b_4` with operands on `0→2 | 2→3`. A tagged six-cell already supplied as a variable lives on the full span `0→3` and fits neither proper outer operand interval. It can enter positive-cut heads, covered by the first row. Unit branches can retain a proper-subspan head with vertex padding, but cannot rebracket across two positive outer factors. Evaluate these unit branches before applying the tag instruction.

## 7. Full algebra and equation check

Map old cells through degree five to Gray, six-cells by the bit assignment, and higher cells to the unique lift. The null seven-head audit proves that every old head has a lift. The resulting map preserves structural composition; right action by `p` is this map.

Add the strict decorated target homs. Fresh heads through five take their Gray values, and fresh output-six heads have bit zero. A proper outer split ending at `C` uses shorter homs, whose arbitrary inputs have no positive bits. The split ending with terminal `3→C` takes its declared unit values, including identities based on the actual transported input. A fresh null seven-head therefore has equal zero-bit faces, or is the declared identity on the same transported value. Positive-cut target operations are strict. Higher heads have the unique lifts.

Every equation of `V` holds:

1. Through degree five, target data are exactly Gray.
2. In degree six, the only exceptions to zero-bit Gray evaluation are transported old raising auxiliaries. There is no exterior transport for these auxiliaries in the presentation. Their earlier auxiliary-lift guards remain proper earlier inner squares; a final action does not relocate the premise. Unit branches were already normalized. Every other six-equation uses zero-bit heads in identical contexts and preserves the Gray tableau, hence the erasure test.
3. From degree seven upward, actual parallel terms with the same base have exactly one lift with their prescribed actual boundary. Every applicable equation has actual parallel sides and equal Gray values, and hence holds.

Positive bits occur only on the full terminal interval `0→C`. There is no nonidentity interval entering `0` or leaving `C`; such a value cannot enter a proper outer binary operation. It is allowed in all positive-cut operations and structural contexts, already checked above. This covers arbitrary assignments to the added cells.

The projection to the full Gray base preserves every operation and reflects identities in every hom ending at `C`. A letter selected by saturated ord has identity image in any receiving Gray algebra, hence in this base; identity reflection makes its actual value an identity. Thus `C` is saturated ord.

The sides of (1) have the same base six-cell with positive `W` and zero `T`, and receive bits one and zero. They have the same actual five-boundaries because target homs agree with Gray through degree five. They are distinct parallel six-cells.

## Result and scope

The full auxiliary observation family fails the ord implication with two observations of fixed hom degree two. This answers Q4's ord clause negatively and gives a counterexample to Q1 which does not depend on whether the parenthetical observation list includes `J`.

The construction does not answer the independent cone-closure assertion Q2. It also does not exclude a different reading which omits these auxiliaries or their iterated application. Such a reading requires its own boundary proof.



---

## Part C. What is proved about detecting cones

## C.1 Already-parallel observed pairs

Let all vertices of a stipulated detecting cone satisfy literal ObsSplit⁺. Let `(c,c′)` be an observed Split pair ending at its apex `L`, and suppose that `c,c′` are already parallel in the actual algebra.

For each vertex `v`, the equation

\[
 q_v\triangleright c=q_v\triangleright c'
\]

is an ObsSplit⁺ equation ending at `D_v`: it appends a permitted postwhiskering. For every generator `α` of dimension `k`, the equation

\[
 E_{p,k}(c,\lambda_\alpha)
 =E_{p,k}(c',\lambda_\alpha)
\]

is another permitted observation equation ending at a diagram vertex. All these equalities therefore hold. Detection gives `c=c′`.

No invertibility marking is used. Consequently any counterexample to the full Q2 must use a generated pair which is **not parallel at the apex**. A parallel counterexample such as Part A or Part B cannot itself refute Q2.

## C.2 Discrete indexing computads

Literal ObsSplit⁺ is closed under every detecting discrete cone.

Indeed, postwhiskering by each leg is a globular map. If all vertex tests of any same-zero-endpoint pair `c,c′` agree, the vertex tests of their sources and targets agree as well. Induct on global dimension. At dimension one the zero-endpoints already supply parallelism; at each higher dimension the induction identifies both immediate face pairs. Parallel detection then identifies `c,c′`. Thus the vertex maps jointly detect equality even before parallelism has been separately assumed. Apply this to each observed pair, whose vertex tests are permitted equations at the diagram vertices.

This proof includes the empty discrete cone if the stated detection hypothesis holds.

## C.3 A face-closed family always satisfies cone closure

Let `F` be a family of pairs of cells with matching zero-endpoints. Suppose it contains contextual Split pairs and is closed under:

1. immediate source and immediate target, down to positive global dimension;
2. postwhiskering by global one-cells;
3. every principal used as a generator test in the specified detecting cones.

Define `F(C)` to require equality of every such pair ending at `C`, on every allowed assignment.

**Theorem.** `F` is closed under all stipulated detecting cones, independently of their markings.

**Proof.** Induct on the global dimension of a generated pair at the apex. Its two immediate face pairs belong to `F` and have smaller dimension, so the induction identifies them. In dimension one the specified zero-endpoints already give parallelism. The pair is therefore eligible for detection. Every vertex test and every generator test belongs to `F` by closure and ends at a diagram vertex. They are equal there by hypothesis. Detection proves equality at the apex. This argument does not require finiteness of the indexing computad. ∎

One explicit family, denoted here `FacePrinSplit`, is the finite closure of Split under the three displayed operations. It implies (I), is cone-closed by this theorem, and is the least family with these three syntactic closure properties. **The implication from ord to this family has not been proved here.** Nor has it been proved to be logically weaker than literal ObsSplit⁺. Those implications cannot be supplied by naming the family a repair.

## C.4 The unsatisfied face obligation for literal ObsSplit⁺

The required statement is that the immediate face equations of every observation word follow from generated equations of smaller output degree at the same final target. Output degree is a valid well-founded measure. The measure alone does not prove membership in the equation family.

For example, the unary recursion gives a source of the form

\[
 z_u=E_{p,1}(u,\lambda),\qquad s z_u=A;T[u],
\]

where `A` is a fixed preceding head and `T[-]` is a structural insertion; replace `u` by `v` for the second expression. A later mixed observation has lower faces using an expression such as

\[
 E_{p,q}(A;T[u],\mu)
 \quad\hbox{versus}\quad
 E_{p,q}(A;T[v],\mu),\qquad q\ge2.
\]

The literal observation-word grammar does not explicitly permit inserting arbitrary chronological prefixes and suffixes **between** two observers. The original contextual Split pair has identity Gray image, while the positive prefix here need not. An unguarded mixed subdivision could distribute the observer over this paste, but [P, §2] supplies unconditional subdivision for unary observations, and a guarded equation for the mixed case. Split does not make that guard an identity.

This is a missing proof obligation, not a proof of nonclosure. Additional auxiliary observations may impose enough equalities to resolve it; the current audit has neither established that derivation nor produced an all-equations-checked countermodel to Q2.

## C.5 Why top test equality cannot replace the boundary argument

Parallel-only detection does not imply injectivity on arbitrary top component tuples. Already in a lax-arrow category, a transfor can have vertex arrows `f₀,f₁` and a comparison

\[
 \eta:r;f_1\Rightarrow f_0;s.
\]

Distinct source arrows `r,r′` can satisfy `r;f₁=r′;f₁`. The same `f₀,f₁,η` is then compatible with distinct source cones. This is consistent with detection for parallel transfors. A proposed argument applying detection before identifying the source cones would be using a stronger hypothesis than the one in the question.

For genuine V-lax limits, the report proves the cone lemmas only for the component tests stipulated in the question, or for an enlarged test family whose operations are included in `F`. It does not assert an independent construction of the missing V-valued lax internal hom or silently replace its higher tests.

---

## Part D. Minimality and the alternative-reading question

## D.1 The demanded all-observation family does not exist

Let `A` be any equation family containing Split and closed under every observation in the attachment and under postwhiskering. Induction on a finite observation word shows that `A` includes every equation in literal ObsSplit⁺.

In particular it includes the Part B equation

\[
 b_4^\epsilon(K(u,B),M)\triangleright p
 =b_4^\epsilon(K(v,B),M)\triangleright p.
\]

The final object in that model is saturated ord and violates this equation. Therefore **no such `A` can be implied by ord**. Adding more equations to the family cannot repair this failed implication: it only makes the target predicate stronger.

This is stronger than saying that the literal family lacks a minimality proof. The class of equation families satisfying all the listed requirements is empty.

## D.2 Exact criterion when the observation-closure requirement is dropped

There is a precise reduction for the unrestricted alternative-reading question. In each V-algebra let

\[
 O_0=\{C:C\text{ is saturated ord}\},
\]

and define `O_{n+1}` to consist of `O_n` together with every apex of a stipulated finite detecting cone all of whose diagram vertices belong to `O_n`. Let

\[
 O_\infty=\bigcup_{n\ge0}O_n.
\]

Because every indexing computad has finitely many vertices, a cone with all vertices in `O_∞` has them all in one finite stage. Its apex is then in the next stage. Thus `O_∞` is cone-closed. Induction also proves that it is the least cone-closed class of targets containing ord.

Consequently, a semantic predicate `P` satisfying

\[
 \mathrm{ord}\Longrightarrow P\Longrightarrow(I)
\]

and closed under all these detecting cones exists **if and only if**, in every V-algebra,

\[
 O_\infty\subseteq\{C:(I)\text{ holds at }C\}.
\]

Necessity follows from minimality of `O_∞`; for sufficiency choose `P=O_∞`. A failure is witnessed by a finite tree of detecting cones with ordinary leaves and an apex violating (I). Neither countermodel in this report supplies such a tree. This criterion is exact, but the universal inclusion itself remains unproved and unrefuted here.

---

## Part E. Executable checks, provenance, and remaining scope

The two Python programs in the evidence archive are complete and run with the standard library:

```bash
python3 verify_observed_split_flags.py
python3 verify_observed_split_degree_two.py
```

The first checks the degree-five Boolean composition and the actual `E₃₂`/`E₃₃` route pattern: 1,331 associativity cases, 14,641 interchange cases, 576 seed assignments, 5,184 bridge-layer pairs, and 1,331 positive-cut/context assignments. The direct versus split witness has square counts one and two and the same Gray counters `(0,3)`.

The second checks the three-factor degree-six construction: 24,389 associativity cases, 707,281 interchange cases, 252 coefficientwise lower-face checks, 12,096 critical null-bridge cases, 24,389 positive-cut/context cases, and 45 parent/unit cases.

These finite checks do not enumerate every V-algebra or replace an all-degree proof. The proof of the nonnegative-coordinate law is algebraic; the finite constructor inventory verifies the only exceptional rank; uniqueness over the prescribed base and actual boundary handles all higher equations. The source files were fetched at the exact commits specified by the attachment. Their hashes and the generated-file hashes are recorded in the archive manifest.

The unresolved claims are Q2 for nondiscrete detecting cones, the unrestricted alternative-reading clause of Q3, and the independent cone-closure clause of Q4. The report proves no countermodel or positive theorem for those claims. It does prove that the proposed all-auxiliary reading, including its fixed-degree-two restriction, cannot have the required implication from saturated ord.

## Primary sources

- **[P]** [All-degree presentation, Response 1, §§1–2](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md): seed boundaries, raising recurrence, restricted fixed hemispheres, Gray tables, and guarded equations.
- **[r5]** [Round 5](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md): “The two variations at once,” “Raising a globe in arbitrary bidegree,” and “Quotient equations and the window induction.”
- **[r8]** [Least theory V, Response 1](https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md).
- **[S]** [Inner Split family](https://github.com/AHartNtkn/CaTTExp/blob/2091f7d2683adaaf65c4cf0f392ba5caae3731ef/notes/conjectures/answered/inner-split-family-2026-12-14.md).
- **[C]** [Free-model invertibility round 5](https://github.com/AHartNtkn/CaTTExp/blob/39c4bc8fb807f08f15be74232aa932eb9899e8d3/notes/conjectures/answered/free-model-invertibility-r5-2026-12-14.md): Part A §§2–3 for the exact Split pair and its four-head count; background (Q3) for the location of a transported conditional premise; Appendix G for arbitrary-algebra saturation conventions; Appendix I for the distinction between earlier positive heads and their target observations.
- **[L]** [Split objects and lax limits](https://github.com/AHartNtkn/CaTTExp/blob/2dfa3f8c1432638bb3ee339880956a8b1f454a2a/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md): Response 1 §§8–9 for original parallelism and the observation-word reading.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial.**
- Q1 is negative: saturated ord does not imply ObsSplit⁺. Two countermodels are given, in degree 5 (using J) and degree 6 (using K and a raising bridge, fixed operands of hom degree 2).
- Q3's demanded family does not exist: every family containing Split and closed under all the stated observations already contains the counterexample equation.
- Q4's ord clause is negative.
- Q2 (cone closure of literal ObsSplit⁺) is open. It is proved for already-parallel observed pairs and for discrete cones. Any face-closed family (closed under immediate faces, postwhiskering and the cone's generator tests) is cone-closed.
- Exact criterion (Part D): a predicate with ord ⇒ P ⇒ (I) that is closed under all detecting cones exists iff the least cone-closed class O_∞ generated by the ord objects lies inside (I) in every V-algebra.

- *Scripts.* The evidence zip is in `tools/researcher-checks/observed-split-limits-evidence.zip`. I copied it to a separate run directory and ran both checkers with `python3 -B` from there; both exit 0.
  - `verify_observed_split_flags.py`: the degree-5 Boolean composition (1,331 associativity and 14,641 interchange cases, among others).
  - `verify_observed_split_degree_two.py`: the degree-6 three-factor construction (707,281 interchange cases and 12,096 critical null-bridge cases).
  The all-degree algebra checks are paper proofs (constructor audits).
- *The failing premise, checked against [P].* The prompt asserted that every auxiliary annihilates a moving input with identity Gray image. [P] gives π K(x, B)₄ = A¹ ⊗ B and π J(x, y)₄ = A¹ ⊗ B¹. These use a face of x, not its top chain. So K(x, B) and J(x, y) need not have identity Gray image when x does. I checked these chains against the cited tables; this is where ord ⇒ ObsSplit⁺ breaks.
- *Relation to the previous answer.* `split-objects-lax-limits-2026-12-14.md` §9 proved ord ⇒ ObsSplit and cone closure for ObsSplit, which uses only postwhiskering and outer unary cylinders. That is the vertex-and-edge detection convention, so it covers one-dimensional indexing computads. ObsSplit⁺ adds the principal and auxiliary observations needed for higher indexing computads, and that extension fails. So:
  - for limits over graphs, ObsSplit stands;
  - for higher indexing computads, no observation-closed family works;
  - the remaining route is Part D's semantic class O_∞, or a face-closed family that ord can be shown to imply.
- The decision (S48(c)) and any follow-up belong to the split-marks thread.
