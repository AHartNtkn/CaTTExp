# Is the full family of composite-crossing laws admissible over the least theory with directed interchange?

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations (Researcher Responses 1–34).*
- *[r6] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md>: §2, items (K47)–(K50) (requirements 1–5 for T₁₂).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V; undecidability of admissibility).*
- *[r9] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md>: Researcher Responses 2–5 (laws visible on pasting diagrams).*
- *[r10] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md>: §2 item (K73) and Researcher Response 3 (decidability).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*

**What we are asking for.** In a strict theory where interchange is a directed cell at every level, the interchanger of a composite and the paste of the interchangers of its factors are two parallel cells. Gray categories identify them (that is how their interchanger is functorial in each variable). The least admissible theory V identifies them for interchangers along a 0-cell but not along higher cells. We ask whether **all** these identifications can be added to V at once, in every degree, without losing admissibility, or else exactly which subfamilies can.

## 1. Setting

**Composition.** Reflexive globular sets with partial compositions ∗ₖ of n-cells along k-cells (k < n), in diagrammatic order, strictly associative and unital, with whiskering by lower cells strictly functorial (ω-sesquicategories).

**The signature.** The T₁₂ signature of [r5]: the sesquicategory operations; for every k < l an elementary interchanger, which for (l+1)-cells F : f ⇒ f′ and G : g ⇒ g′ in interchange position along a k-cell is the (l+2)-cell
```
ι_k(F, G) : (f ◁ G) ∗ₗ (F ▷ g′)  ⇛  (F ▷ g) ∗ₗ (f′ ◁ G);
```
naturality cells per varying argument with Leibniz-signed orientations; higher cells between routes; and the auxiliary operations of the completion (binary joins h(A, B), lifts W(A, B) of binary globe tensors, H_L, H_R, K, J, shifted joins). An interchanger along k = 0 is **outer**; along k ≥ 1 it is **inner**. More generally a contextual letter is *inner* if the quotient of requirement 4 below sends it to an identity.

**Requirements.** A strict theory on this signature is *admissible* if its free objects F(Γ) on finite globular pasting diagrams Γ satisfy:
1. an explicit combinatorial description by generators with explicit boundaries;
2. two cells of the same dimension using the same generators, in an expanded basis, are equal;
3. every elementary interchanger exists and its reverse does not;
4. making every interchanger along a k-cell with k ≥ 1 an identity gives the free Gray-enriched category on Γ, and making every interchanger an identity gives the free strict ω-category on Γ;
5. closure under substitution of cells for generators.

**V** is the least admissible theory on pasting diagrams: the forced base B (structural operations, the presentation of [P], face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every admissible E and every Γ the identity on letters gives a generator-preserving map F_V(Γ) → F_E(Γ). ([r8] Response 1.)

**The composite-crossing laws.** For k ≥ 0 and cells in interchange position along a k-cell:
- *left split* Lₖ(F₁, F₂; G): ι_k(F₁ ∗ F₂, G) equals the paste of ι_k(F₁, G) and ι_k(F₂, G), with their whiskerings;
- *right split* Rₖ(F; G₁, G₂): the mirror statement for a composite right input.

Here F₁ ∗ F₂ is the composite along the dimension in which the crossing moves, and the laws are imposed in every degree (F, G of any dimension above k + 1) and for every substitution instance, including composites of loops (F₁ = F₂ = X for an endomorphism X). Write **Split** for the set of all Lₖ, Rₖ with k ≥ 1, in all degrees. (The laws with k = 0 are in B.)

**Known results (all proved).**
- (K73) [r10]: if a finite set S of unconditional equations holds at every generic T₁₂-tuple, then V + S is admissible; if S fails at a generic Gray or strict tuple, V + S is not admissible. In particular V + {L₁ at degree 4} and V + {R₁ at degree 4} are admissible and distinct.
- [r9] Response 2: T₁₂ contains the degree-4 inner splits, but the degree-5 cells I₂(H_e², H_l) and the paste of two I₂(H_e, H_l), for proper 4-loops H_e, H_l on adjacent doubled blocks, are distinct in T₁₂. So **Split is not T₁₂-valid**, and (K73) does not apply to it.
- [r9] Response 3: on the eight-span arity of (K63) with proper 4-loops X, Y, the law S_{d,p} (E(X^{dp}, Y) equals the paste of p crossings of X^d past Y) fails in V; every selection of S_{d,p} admitted by a positive conserved weight f with f(dpm) = p f(dm) is admissible over V (f(m) = m admits them all); the resulting profiles embed the inclusion order of sets of primes. These laws are instances of Split.
- [r9] Response 4: admissibility over V is not closed under finite unions. [r8]: admissibility of a law set is undecidable in general.
- Every member of Split holds in the free Gray-enriched and free strict ω-categories (both sides become identities), so requirement 4's quotients are not obstructed outright.
- [r10] Response 3: equality and reachability in F_{V+S}(Γ) are decidable for T₁₂-valid finite S with input arities of height at most 3.

## 2. Questions

**Q1 (main).** Is V + Split admissible, in every dimension? If yes, are equality and reachability in F_{V+Split}(Γ) decidable, uniformly in Γ and the degree? If no, give a finite pasting diagram and a pair of cells on which requirement 3 (or 2, or 4) fails, and describe the largest admissible subfamily of Split that is closed under substitution and whiskering, if one exists. Otherwise show that none exists, by exhibiting two such subfamilies with no admissible common extension.

**Q2.** Whatever the answer to Q1: is there a natural class of strict algebras (for example, algebras in which every inner interchanger is built from Gray tensor structure at each level) whose free objects on pasting diagrams are exactly those of V + Split, or of the largest subfamily of Q1?

**Q3 (fallback, only if Q1 is out of reach).** Q1 for the left laws alone (all Lₖ, k ≥ 1), or for all of Split restricted to global degree ≤ 6.

## 3. What counts as a solution

A complete answer to Q1 (positive with decidability, or negative with the largest subfamily or its non-existence). Otherwise an answer to Q3.

## 4. Literature (searched 2026-12-14)

- Gray categories and their interchanger axioms: Gordon–Power–Street, *Coherence for tricategories*, Mem. AMS 1995; Forest–Mimram, arXiv 2109.05369 (Gray categories as 3-sesquicategories with an interchanger subject to composite-crossing axioms).
- Ara–Maltsiniotis, arXiv 1607.00668 (lax Gray tensor of strict ω-categories); Gepner–Heine, arXiv 2510.10504 (oriented categories).

None treats directed interchange at inner cuts with the composite-crossing laws in every degree.


# Researcher Response 1

## The full inner split family is admissible

## Result

Use exactly the signature, unit declarations, guarded equations, and elementary-interchanger convention fixed in `inner-split-family.md`. Put

\[
E_{\mathrm{sp}}=V+\mathrm{Split}.
\]

**Theorem.** The following statements hold.

1. \(E_{\mathrm{sp}}\) satisfies all five admissibility requirements on every finite globular pasting diagram, in every dimension.
2. Equality and directed reachability in \(F_{E_{\mathrm{sp}}}(\Gamma)\) are decidable, uniformly in the finite diagram \(\Gamma\), the dimension, and the input terms. A positive reachability answer can return a witnessing term.
3. These free algebras are precisely the free strict cubical \(V\)-algebras defined in §9 by a universal square construction in sesquicategories.
4. The largest admissible subfamily of \(\mathrm{Split}\) is therefore \(\mathrm{Split}\) itself. The left-only family and the family restricted to global output degree at most six are also admissible and have the same kind of uniform decision procedures.

The proof uses the established presentation and low-dimensional results cited in the question. Its new step is a **simultaneous grading in every dimension**, including the correction to the double-variation auxiliary. The one-rank regrading in [r9, Response 4][r9-full] cannot simply be iterated while leaving the other charges unchanged.

This is a mathematical proof relative to those stated background results, with an accompanying executable check of its polynomial identities and finite window examples. The executable check is not a formalization of the complete globular presentation.

## 1. Which additional equations are required

Write \(I_d(A,B)\) for the adjacent positional square of global output degree \(d\). Its operands have degree \(d-1\); its cut is \(d-3\). Thus the inner family begins at \(d=4\).

The constructors in [P, §1][P] define an elementary crossing at a smaller cut by fixed whiskerings and repeated reduction to an adjacent placement. Fixed whiskering preserves chronological composition. Consequently, a split for a nonadjacent placement follows by applying the adjacent split to the transported operands and retaining the prescribed flanks. Conversely, the adjacent laws are members of the requested family.

It is therefore enough, and is equivalent, to impose the two adjacent split schemas at every \(d\ge4\). Their arguments are arbitrary typed cells. They are not restricted to generating globes or to distinct arguments.

For example, the left split acts on the three intermediate histories

\[
BA_1A_2\longrightarrow A_1BA_2\longrightarrow A_1A_2B,
\]

with the fixed actions at the current layers understood. The direct square and this two-square paste have the same two faces. The right split has the corresponding three histories with the other operand subdivided. These are the placements specified in [P, §2][P].

Only two new top replacement schemas are required at a given degree. Equations in lower degrees are evaluated when normalizing the arguments and flanks of a higher call.

## 2. The invariant needed from the presentation

For a fixed finite diagram \(\Gamma\), we construct integer-valued functions

\[
\mu_d:F_{E_{\mathrm{sp}}}(\Gamma)_d\longrightarrow\mathbb N,
\qquad d\ge4,
\]

with these properties:

1. An identity has charge zero. Every proper contextual letter has strictly positive charge.
2. Chronological composition adds charges. A fixed lower action preserves the charge of the active cell.
3. Every defining equation preserves charge.
4. Every \((d+1)\)-cell \(Z\) satisfies
   \[
   \mu_d(sZ)=\mu_d(tZ).
   \tag{2.1}
   \]

“Proper” here is a condition on a constructor call **after its declared unit specializations have been evaluated**. A call to an auxiliary with a unit argument may specialize to a nonidentity word in other constructors. That word receives its actual summed charge; the proper-call formula for the original auxiliary is not used.

The first three ranks and the charge \(\mu_4\) are the ones in [P, §3][P]. In particular:

- the first three ranks have effective finite bounds on each finite diagram;
- \(\mu_4\) is positive on proper letters, additive, and invariant under fixed actions;
- it respects both unrestricted degree-four inner splits;
- it satisfies (2.1) for every degree-five constructor, including all substitutions and fixed actions.

The last assertion includes the cochain correction in the published degree-four grading. Replacing it by a raw count of degree-four calls would not suffice.

The higher construction below changes the numerical charges assigned to calls. It changes neither their boundaries nor the operations in the signature.

## 3. The simultaneous charge assignment

### 3.1 Square charges and the seed notation

For \(d\ge5\) and a proper adjacent square \(e=I_d(U,V)\), define

\[
\pi_d(e)=\mu_{d-1}(U)\mu_{d-1}(V).
\tag{3.1}
\]

Any fixed actions already specified in the seed placement are retained. Their presence does not change the charge of the active operand.

Use the seed names from [P, §1][P]:

- \(W:abc\to hf\) is the principal \((2,2)\) operation; \(b\) is its middle positional square.
- \(f_x\) is the positional square exchanging the variation \(x\) with the lower unary \(f\).
- \(c_y\) is the positional square exchanging the lower unary \(c\) with the variation \(y\).
- \(s\) exchanges the two variations at the history \(ACB\).
- \(H_{\mathrm{dbl}}:R'\to D\) denotes the operation named \(H\) in the double-variation seed. This is distinct from \(H_L,H_R\) and from the loop witnesses also called \(H\) in earlier examples.
- \(\Xi=I_d(s,W)\) is the positional square in the first route bounding the corresponding \((3,3)\) principal. Here \(s,W\) have degree \(d-1\).

### 3.2 Complete table above degree four

For each proper call of global output degree \(d\ge5\), use the following table. Each row is applied at every shift at which that operation has degree \(d\).

| Proper call | Charge |
|---|---:|
| \(I_d(U,V)\) | \(\pi_d(I_d(U,V))\) |
| shifted \(h(A,B)\) | \(1+\pi_d(b)\) |
| \(K(x,B)\) | \(\pi_d(f_x)\) |
| \(H_R(A,y)\) | \(1+\pi_d(c_y)\) |
| \(J(x,y)\) | \(1+\pi_d(c_y)+\pi_d(s)+\pi_d(f_x)\) |
| \(H_{\mathrm{dbl}}\) | \(1+\pi_d(\Xi)\) |
| cut-zero unary with moving input \(z\) and stationary edge \(b_0\) | \(\mu_{d-1}(z)\,|b_0|\) |
| cut-zero \(H_L(x,B)\), necessarily of global degree five | \(\mu_4(x)\,|s_2B|\) |
| every other proper call, including input globes, principals, \(G\), and recursively declared interior bridges | \(1\) |

The symbol \(|b_0|\) is the positive edge length from the original low-rank grading. The charge on a chronological word is the sum of the charges of its letters. A contextual letter receives the charge of its proper head.

The table is recursive in dimension, not circular. Each \(\pi_d\) uses only charges of degree-\((d-1)\) operands. The symbols \(b,f_x,c_y,s,\Xi\) name explicitly specified square calls from the seed table; evaluating their \(\pi_d\) requires only their lower operands. Every remaining nonconstant entry also uses strictly lower data.

Every proper entry is positive. In particular the square operands, the moving inputs of proper unaries, and the stationary edges appearing in the two exceptional outer entries have positive charges or positive lengths.

### 3.3 Unit arguments are evaluated first

The preceding table is **not** extended to degenerate calls by substituting zero into its polynomials.

For example, the declared specialization at a unit left variation is

\[
K(1,B)=W,
\qquad
J(1,y)=(yW);H_R,
\tag{3.2}
\]

with the required flank on \(H_R\). If the surviving calls are proper, their charges are respectively

\[
1,
\qquad
1+\bigl(1+\pi_d(c_y)\bigr).
\]

Naively substituting \(\mu(x)=0\) in the proper \(K\) or \(J\) formulas gives different numbers. Those numbers are not used.

Evaluation of a declared unit branch either removes a constructor or replaces it with the prescribed earlier seed or unary word. Its charge is then computed on that word. The compatible simultaneous unit declarations in [P, §1][P] make this evaluation unambiguous.

## 4. Conservation in every dimension

The proof is simultaneous induction on the output degree. The established \(\mu_4\) supplies the base. We verify equations at the current degree, then conservation on the faces of the next degree. The recursive bridge step uses only previously established conservation.

### 4.1 The split equations

For \(d\ge5\), let \(a_i=\mu_{d-1}(A_i)\) and \(b=\mu_{d-1}(B)\). For a proper left split,

\[
\mu_d(I_d(A_1A_2,B))
 =(a_1+a_2)b
 =a_1b+a_2b.
\tag{4.1}
\]

The two summands are the charges of the two squares on the expanded side, including their fixed actions. The right split uses

\[
a(b_1+b_2)=ab_1+ab_2.
\tag{4.2}
\]

A unit piece gives its identity square and leaves the other piece; a unit unsplit operand makes the whole comparison an identity. Thus the normalized unit instances also preserve charge.

No distinctness assumption occurs in (4.1). In particular, for a proper endomorphism \(X\),

\[
\mu_d(I_d(X^r,Y))
 =r\,\mu_{d-1}(X)\mu_{d-1}(Y)
\]

for every positive integer \(r\).

The existing outer unary subdivisions remain homogeneous because their charges are products of the moving charge and the stationary length. Their three transport equations preserve those factors. The bottom equations are covered by the unchanged low grading. There are no other unguarded proper top equations above degree four in [P, §2][P].

### 4.2 The \((2,2)\) seed

For a shifted \(W\) whose faces have degree \(d\ge5\), the surrounding unaries \(a,c,f\) retain charge one. Put \(b_* =\pi_d(b)\). Its two routes have charges

\[
\mu_d(abc)=1+b_*+1
           =(1+b_*)+1
           =\mu_d(hf).
\tag{4.3}
\]

The outer instance with degree-four faces is covered by the original \(\mu_4\), including its original join factorization.

### 4.3 The single-variation seeds

At the rank of the path letters in these seeds put

\[
u=\pi_d(f_x),\qquad v=\pi_d(c_y),\qquad
p=\mu_d(c_x)=\mu_d(H_L),\qquad
q=\mu_d(a_y)=\mu_d(f_y).
\tag{4.4}
\]

The equalities defining \(p,q\) are part of the original outer unary calculation. At positive cuts each is one. At the bottom outer cut they are the moving degree-four charge multiplied by the length of the corresponding stationary degree-two face; those face lengths agree. The inner unary variations \(b_x,b_y\) retain charge one.

The two routes of \(E_{32}\) have charges

\[
\mu_d(W,f_x,H_L)=1+u+p
 =p+1+u=\mu_d(c_x,b_x,K).
\tag{4.5}
\]

The two routes of \(E_{23}\) have charges

\[
\mu_d(a_y,b_y,c_y,W)=q+1+v+1
 =1+(1+v)+q=\mu_d(W,H_R,f_y).
\tag{4.6}
\]

The lower faces of \(H_L,H_R\) have equal charges because they compare the same join at two layers connected by the input variation. The lower faces of \(K\) are the \(abc\) and \(hf\) schedules with the same additional pure variation; (4.3) and the degree-four base prove their equality.

### 4.4 The double-variation seed

Put additionally \(z=\pi_d(s)\). The five routes in [P, §1][P] are

| Route | Successive calls |
|---|---|
| \(P\) | \(a_y,b_y,c_y,s,W,f_x,H_L\) |
| \(P'\) | \(a_y,b_y,c_y,W,s,f_x,H_L\) |
| \(L\) | \(W,H_R,f_y,s,f_x,H_L\) |
| \(R'\) | \(a_y,b_y,c_y,s,c_x,b_x,K\) |
| \(D\) | \(c_x,b_x,J,f_y\) |

Every route has charge

\[
                         p+q+2+u+v+z.
\tag{4.7}
\]

For example,

\[
\mu_d(D)=p+1+(1+u+v+z)+q.
\]

This proves conservation on the faces of \(G,H_{\mathrm{dbl}}\). The lower faces of \(J\) have equal charge by the same \(abc\)/\(hf\) calculation with both pure variations inserted.

One dimension higher, the routes bounding \(E_{33}\) are

\[
(\Xi,E_{23},G),\qquad(E_{32},H_{\mathrm{dbl}}).
\]

If \(r=\pi_{d+1}(\Xi)\), their charges are

\[
                         r+1+1=1+(1+r).
\tag{4.8}
\]

Equation (4.8) explains the additional row for \(H_{\mathrm{dbl}}\). Leaving its old charge equal to two would leave residual \(r-1\). When the lower square \(s\) has been split, \(r\) need not equal one.

The bottom outer instance is included in (4.5)–(4.8). In particular, if

\[
X=\mu_4(x),\quad Y=\mu_4(y),\quad
C=\mu_4(c),\quad F=\mu_4(f),
\]

then \(u=XF\), \(v=CY\), \(z=XY\), and

\[
\mu_5(J)=1+XF+CY+XY.
\tag{4.9}
\]

Replacing \(C,F\) by one in this outer instance would be unjustified. The displayed formula uses their actual degree-four charges.

### 4.5 Unit seeds

Apply the unit specializations before checking the route sums. With \(x=1\), the five double-seed routes reduce to the two boundary routes of \(E_{23}\); the declarations give \(J=(yW);H_R\), \(G=1\), and \(H_{\mathrm{dbl}}=E_{23}\). With \(y=1\), they reduce to the two boundary routes of \(E_{32}\); the declarations give \(J=K\), \(G=E_{32}\), and \(H_{\mathrm{dbl}}=1\). Their conservation is therefore (4.6) or (4.5). At two units both reduce further to the same earlier declaration.

The unit branches of the single-variation seeds similarly reduce to \(W\), a unary, or an identity. A fixed input reducing to an edge selects the unary construction; reduction to a vertex selects a pure action. These are the prescribed branches, not additional equations.

### 4.6 Stability between two input layers

The raising recursion requires more than the numerical seed identities. It requires equal charges for the **same chosen hemisphere expression** evaluated on two layers joined by the varying cell.

Suppose \(x^0,x^1\) are degree-\(r\) cells joined by an \((r+1)\)-cell. For \(r\ge4\), their top charges agree by the lower-dimensional induction. Their lower faces agree by globularity; hence every lower row charge agrees as well. It is not asserted that arbitrary parallel cells have equal charges. When this assertion is used to check \(\mu_d\) on a degree-\((d+1)\) raising constructor, the predecessor rank \(r\) satisfies \(r+1\le d\); its charge conservation is therefore already established.

Above degree four, each proper head charge in §3 is a polynomial in charges of lower terms and fixed edge lengths. Induction on its defining expressions therefore gives the same value at the two layers. Structural products add these values, and fixed actions retain them.

This argument is piecewise: positivity and lower conservation give the same identity/nonidentity pattern at both layers, so both evaluations select the same unit-specialization branch before applying the proper formulas. In the low rank where a variation has degree-four output and degree-three inputs, the original low-dimensional nonempty-face result supplies the same fact. Equivalently, a proper degree-three cell cannot be parallel to an identity there: it would be a nontrivial degree-three endomorphism, excluded by the original Gray projection argument [r8, Response 1][r8-min].

The exceptional degree-four hemisphere charges use the established low theorem. For example, the existing degree-five unary or join-variation boundary compares the two degree-four calls together with the same pure insertion. Equality of its total charges permits cancellation of that insertion, giving equality of the paired call charges. Thus the layer assertion also holds when a later raise reaches one of the original degree-four seed expressions.

### 4.7 Arbitrarily high bridges

In the recursion of [P, §1][P], the bottom bridge is the pure insertion of the new varying input. Its two prescribed placements have the same charge. At each subsequent rank, the two new routes consist of:

1. the same chosen old hemisphere at the two input layers, transported by the prescribed fixed actions; and
2. one preceding bridge on each route.

The first terms have equal charge by §4.6. The preceding bridges both have charge one when proper. If the preceding bridge is a bottom insertion, its two charges instead agree by the bottom case. Degenerate branches reduce to the earlier construction and satisfy the same assertion.

This proves conservation for every raising bridge and principal, including the switch of the raised argument and the restriction of a fixed operand to a hemisphere. The induction does not assume that a lower square, join, or \(J\) retains its native charge.

An elementary square permutes the same two lower words. A unary places the same pure variation next to two corresponding preceding calls, whose charges agree by §4.6. Input globes have their original generating faces. Together with §§4.2–4.7, this exhausts the constructor list of [P, §1][P] and proves (2.1).

The same induction proves positivity of the immediate source and target of each proper higher head. It starts with the published low cases; a new bridge retains a proper bottom insertion or a preceding proper bridge in both routes. This is the nonempty-face fact used when evaluating unit tests.

## 5. Guarded equations and the exact quotients

First construct the free tables using the structural laws, the explicit unguarded laws of \(B\), all split laws, and the declared unit specializations. The charge proof applies to these provisional tables.

Every proper test in the guarded table of [P, §2][P] is a fixed action on an inner positional comparison of proper source rows, or a displayed nonempty paste with such a proper comparison. Its charge is positive. Since every equation already imposed preserves charge, it cannot equal an identity.

If a test succeeds, the same nonempty-face argument as in [r5, Response 10][r5-guards] forces the corresponding unit specialization. In that specialization the two conclusions reduce to the prescribed same unary word, the prescribed earlier seed, or identities with equal faces. This covers the shifted joins, the auxiliary lifts, the mixed-paste equations, and the whiskering and triple tests. Their original unit calculations use the unchanged declarations; the new equations do not invalidate those calculations.

The provisional free tables therefore satisfy every guard. Adding the guarded equations changes none of them. They are the free \(E_{\mathrm{sp}}\)-tables, and the charges descend to their cells. In particular, the added split laws do not make a proper input or a proper test into an identity.

For the quotient by all inner identities, every split equation is already true: its two sides are the prescribed identities in the strict homs of the Gray-enriched algebra. Thus

\[
(V+\mathrm{Split})/(\text{inner identities})
 \cong V/(\text{inner identities})
\tag{5.1}
\]

on free algebras. This follows directly from the universal property: adjoining equations already valid in the target quotient imposes no further quotient relation. The right-hand side is the required free Gray-enriched category by the background theorem for \(V\). The same argument after imposing all interchanger identities gives the required free strict \(\omega\)-category. This proves requirement 4.

## 6. Directedness survives all the split equations

### 6.1 The established window argument

We use the directedness criterion proved in [r5, Responses 8–10][r5-windows]. On a degree-\(d\) chronological word, a contextual letter has a closed interval in its immediate source row. Its initial endpoint is the charge of its immediate prefix; its length is the charge of its active source, evaluated under the same fixed lower actions. Conservation identifies the source and target interval lengths.

For a cut point \(c\), call a nonempty interval early if it lies in \(( -\infty,c]\), and late if it lies in \([c,\infty)\). A word is separated when every proper letter is early or late. Its color list is the chronological list of these two colors.

The published proof establishes two forward-step properties:

- an elementary positional exchange puts the earlier active interval first and cannot destroy the predicate “an early letter precedes a late letter”;
- every other proper constructor has source intervals covering its complete active interval with positive successive overlaps, and a nonempty target there. On a separated source it therefore replaces a nonempty one-color list by another nonempty list of that same color.

The coverage checks use the actual seed boundaries and the bridge recursion. They require positive lengths, conservation, and fixed-action invariance; they do not require that those lengths equal one. Those three hypotheses have just been proved for the simultaneous charges. The coverage checks therefore apply unchanged.

### 6.2 Bidirectional check for a new split

The additional requirement is that each split preserve separation and the relevant color predicates in **both** directions.

For a left split put

\[
a_1=\mu_{d-1}(A_1),\quad
a_2=\mu_{d-1}(A_2),\quad
b=\mu_{d-1}(B).
\]

Suppress the common translation supplied by the exterior prefix. The direct crossing has interval

\[
                       [0,a_1+a_2+b].
\]

Measured in the indicated common intermediate histories, the child crossings have intervals

\[
                 [0,a_1+b],\qquad[a_1,a_1+a_2+b].
\tag{6.1}
\]

Their union is the parent interval. If all three operands are nonunits, their interiors overlap in length \(b>0\).

If the parent is early or late, both children have the same color. Conversely, if both children are separated, their positive overlap prevents them from having opposite colors. Their union then puts the parent on that same side of the cut. Thus a split replaces one color by two copies of it, and its inverse performs the reverse contraction.

If one moving piece is a unit, its child is deleted and the other child is the original crossing. If the stationary operand is a unit, both sides normalize to the same identity. The right split has the same proof, with overlap equal to the positive charge of the unsplit left operand.

An immediate prefix translates all the intervals by the same charge. An immediate suffix changes none of their initial endpoints. Lower fixed actions preserve the required charges and the common-state calculation. Hence the proof holds in every allowed context.

It follows that each split, in either direction, preserves separation, the presence of each color, and whether an early letter precedes a late letter. These facts remain true under arbitrary chronological prefixes and suffixes: the unchanged surrounding colors have the same ordered-pair relations with the replaced one-color list.

### 6.3 Excluding a reverse

For the proper adjacent rectangle, the source performs its late active update before its early active update; its target performs the early update before the late update. In the four-place version the orders are \(CDAB\) and \(CADB\), with \(A,B\) in the earlier interval. The target has an early-before-late pair and the source does not.

Starting at the target, forward constructor steps preserve that predicate. Every equality replacement, including every added split, preserves it in both directions. No directed cell can therefore return from the target to the source. Reduction by fixed actions gives the assertion for the other elementary cuts.

This proves directedness in output degrees at least six. It includes loop inputs and repeated factors, since the argument uses positive charges and typed placements, not distinct names for the inputs.

Through output degree five, use the established theorem for \(T_{12}\). The degree-four split laws are already valid there. Above degree four, the new split equations identify already parallel cells; they change no degree-four matches. Every degree-five expression still has only lower-degree operands, so every proposed degree-five reverse evaluates to a degree-five path in the original primary table. The comparison preserves the same positive \(\mu_4\) of the active degree-four operands, so their primary images remain nonidentities. The verified guard argument prevents additional lower matches from arising through a newly successful proper guard. The original degree-five no-reverse theorem excludes that path. This is an existence argument: the new equations do change equality of degree-five cells.

This proves requirement 3 in the convention of the cited presentation. It does not assert that every arbitrary chronological whiskering of an elementary square remains without a reverse. The already established padded exchange loops are allowed by that convention and remain compatible with the argument.

## 7. Effective finite layers, normal forms, and equality

At fixed lower faces and fixed top charge, the charge functions and argument bounds give finite sets. They do not make the entire set of cells between two fixed faces finite: powers of a proper endomorphism can have arbitrarily large charges.

### 7.1 Bounds on arguments and flanks

For \(4\le j\le\dim X\), write \(b_j(X)\) for the charge of the degree-\(j\) row of \(X\), using \(X\) itself at its top rank. Either choice of hemisphere below the top gives the same number, by conservation.

If \(U\) is a specified term in a structural paste \(X\), and \(\dim U\ge j\), then

\[
                             b_j(U)\le b_j(X).
\tag{7.1}
\]

At cut \(j-1\), the row is a chronological sum. Below that cut, Godement expansion gives a chronological sum of fixed actions. Above it, conservation equates each intermediate row charge with the exterior row charge. These are the three cases proving (7.1).

The argument-bound proof in [P, §3][P] then applies with the new charges. Both immediate faces of a proper head bound every stored argument in all of its ranks \(j\ge4\). The reason is explicit in its boundary declaration:

- a square or unary displays the pure active arguments in the required rows;
- the \(h,W\) histories display both \(A,B\);
- the single-variation seeds display the moving variation and the other update;
- the \(J,G,H_{\mathrm{dbl}},E_{33}\) histories display both variations;
- a raise displays the new input in its bottom insertion, and the preceding bridge propagates that bound through both subsequent faces. The old hemisphere supplies the bound for the fixed argument.

Fixed flanks are bounded by (7.1). This proof does not compare an argument's charge with its constructor head's charge; a head of charge one may have arguments of much larger charge.

Let \(g\) be two plus the number of vertices and edges of the tree of \(\Gamma\), counting all levels, and put \(M=g+\binom g2\), as in [P]. For normalized degree-\((d-1)\) faces \(s,t\), take

\[
B(s,t)=\max\left(\{2,g,M\}\cup
 \{b_j(s),b_j(t):4\le j<d\}\right).
\tag{7.2}
\]

Every argument and flank of a proper degree-\(d\) letter between these faces has all relevant row charges bounded by \(B(s,t)\). The same bound applies along a chronological degree-\(d\) path, since its intermediate degree-\((d-1)\) charges are conserved. Apply (7.1) recursively to obtain the bound on the arguments and flanks of those lower terms as well.

### 7.2 Finite enumeration

The constructor grammar of [P, §1][P] has finitely many tags through each fixed output degree; every stored argument has strictly smaller degree.

At rank zero use the diagram vertices. At each subsequent rank enumerate a starting lower cell and a list of at most \(B\) contextual records, each specifying a tag, its lower arguments, and the optional lower left and right flanks. Apply the typing, unit, and charge filters. Normalize smaller-rank fields using the already constructed lower algorithm. Identity flanks are encoded by their absence.

The first three ranks use their global finite bounds. At every higher rank, positivity implies that a word of charge at most \(B\) has at most \(B\) proper letters. This is a finite recursion. One additional record over these lower lists enumerates the possible degree-\(d\) letters.

The coarse record estimate in [P] remains available: if \(t_*\) is one plus the number of tags through degree \(d\), set

\[
D=4(d+2)(B+2),\qquad K=2(g+t_*+B+d+2).
\]

The padded record arrays are bounded in number by \(K^{D^{d+2}}\). The new grading changes \(B\) and the charge filter, not the grammar used for this estimate. A complexity-optimal implementation is not required for decidability.

### 7.3 Equality algorithm and its completeness

For \(d\le3\), use the established finite base lists and their equality test. For two degree-\(d\) terms with \(d\ge4\):

1. Normalize lower arguments and faces, evaluate unit branches, and collect each term into its chronological word of contextual letters.
2. Reject if their normalized faces or charges differ.
3. For common faces \(s,t\) and charge \(w\), construct the finite lower lists from (7.2). List the degree-\(d\) alphabet with endpoints in those lists and letter charge at most \(w\).
4. List the typed words of total charge \(w\). Each has at most \(w\) proper letters.
5. Make an undirected graph whose edges are all the actual defining equation instances in this list, in both directions and under all allowed fixed actions and chronological prefixes and suffixes.
6. Decide whether the two words lie in the same connected component. Choose the least word in each component, under a fixed length-lexicographic order, as normal form.

The edge list is finite and complete. Above degree four its positive top schemas are the outer unary subdivisions and transports, together with the two added bare-square splits. Every argument used by these schemas appears on at least one displayed side and is bounded by the face argument. A split piece has charge at most its parent; a unit piece uses the prescribed normalization. The finite bottom table uses only the globally bounded first three ranks. Guarded equations require no additional enumeration, by §5.

Every graph edge is a valid equation, proving soundness. Conversely, collect every term in any equality derivation. Its faces and charge remain fixed. The argument bound places every lower field and intermediate vertex in the finite lists. A lower replacement is already handled by normalization of the field; a top replacement is one of the enumerated graph edges. Thus any derivation becomes a path in this graph. This proves completeness and termination without an assumption of confluence for an oriented rewrite system.

### 7.4 An explicit expanded basis

For the canonical word \(e_1\cdots e_r\), use the finite set of records

\[
\{(d,\mathrm{top},i,e_i):1\le i\le r\},
\]

together with separately tagged expanded records for its source and target. Each \(e_i\) specifies its normalized head, arguments, and flanks. At rank zero use the diagram vertex label. For an identity retain its lower base through the boundary records.

Equality of these sets recovers the ordered canonical word and both lower faces, so it recovers the cell. Repeated letters at different positions have distinct records. In particular, this construction does not identify different powers of a proper loop. This is the position-indexed expanded-basis convention already used in the background result (K50).

The explicit grammar, boundaries, normal forms, and this basis prove requirements 1 and 2.

## 8. Uniform directed reachability and substitution

Given parallel degree-\(d\) cells \(u,v\), we decide whether there is a degree-\((d+1)\) cell \(u\to v\).

For \(d\ge4\), unequal values of \(\mu_d\) exclude such a cell. Otherwise choose a bound including \(g,M\) and all the row charges of \(u,v\) through rank \(d\). Enumerate all degree-\(d\) terms at those bounds with the prescribed lower boundary, then identify them using §7. This gives a finite set of vertices.

Enumerate every contextual degree-\((d+1)\) letter with both endpoints among these vertices. The argument-bound lemma bounds every lower field of such a letter by the chosen bound. Thus the edge list is also finite. Directed graph search decides reachability and stores a witnessing path when one exists. At \(d\le3\), use the original finite degree-\(d\) lists for the vertices and the same construction for edges.

Every actual witness collects into a chronological path of contextual letters. Conservation puts all its vertices in the enumerated list, and the face bounds put all its letters in the edge list. Conversely, any graph path evaluates to a witnessing cell. This proves completeness.

No bound on the charge or length of an arbitrary degree-\((d+1)\) witness is assumed. The finite bound is on the degree-\(d\) vertices and the arguments of individual next-degree letters. A shortest graph path can be returned as the witness.

All term operations and substitutions are computed by evaluating the specified operations and applying the normalizer. Every added equation is a full typed substitution schema. Hence these operations are well defined on normal forms and include substitutions by composites, identities, and loops. This proves requirement 5 and the asserted uniform decidability.

## 9. A strict algebraic description for Q2

There is an exact description in terms of cubical composition in sesquicategories. The universal construction must retain sesquicategorical two-cell composition: imposing strict interchange of its two-cells would add a different equation.

### 9.1 A universal square construction

For two ordinary categories \(C,D\), define a sesquicategory \(\mathcal Q(C,D)\) as follows.

- Its vertices are pairs \((c,d)\).
- Its arrows are generated by \((f,d):(c,d)\to(c',d)\) for \(f:c\to c'\) in \(C\), and \((c,g):(c,d)\to(c,d')\) for \(g:d\to d'\) in \(D\). Each fixed-coordinate family preserves identity arrows and composition in its category.
- For each pair \(f:c\to c'\), \(g:d\to d'\), it has a two-cell
  \[
  \sigma(f,g):
  (c,g);(f,d')\ \Longrightarrow\ (f,d);(c',g).
  \tag{9.1}
  \]
- A square with an identity argument is an identity. A square on a composite in either argument equals its two-square rectangular subdivision.
- Its remaining operations and equations are exactly those of a sesquicategory: vertical two-cell composition and fixed left and right arrow actions, with their units, associativity, and action laws.

This is an explicit generators-and-relations construction. Given a sesquicategory \(S\), a strict sesquifunctor \(\mathcal Q(C,D)\to S\) is uniquely determined by its fixed-coordinate functors and its squares (9.1); it exists exactly when those squares respect identities and both rectangular subdivisions. This is immediate by evaluating the generators and checking the displayed relations.

### 9.2 Cubical composition in a \(V\)-algebra

Fix \(k\ge0\) and degree-\(k\) cells \(x,y,z\), pairwise parallel when \(k>0\). The degree-\((k+1)\) cells \(f:x\to y\) and \(g:y\to z\) are composable at cut \(k\). From a \(V\)-algebra \(A\), form the ordinary category \(C_k^A(x,y)\) whose vertices are degree-\((k+1)\) cells \(x\to y\) and whose arrows are degree-\((k+2)\) cells between them. Composition is the chronological composition at cut \(k+1\). Define \(C_k^A(y,z)\) similarly.

Let \(S_k^A(x,z)\) be the corresponding two-dimensional sesquicategory: its vertices, arrows, and two-cells have global degrees \(k+1,k+2,k+3\). Its operations are inherited from \(A\).

Call \(A\) a **strict cubical \(V\)-algebra** when its structural composition and its specified elementary interchangers extend to strict sesquifunctors

\[
\mathcal Q\bigl(C_k^A(x,y),C_k^A(y,z)\bigr)
 \longrightarrow S_k^A(x,z)
\tag{9.2}
\]

for all such data. The extension sends a vertex pair \((f,g)\) to \(f*_k g\), the fixed-coordinate arrows to their prescribed whiskerings, and \(\sigma(F,G)\) to the specified \(\iota_k(F,G)\). All the other operations and guards of \(V\) are retained.

The extension is unique when it exists. By §9.1, its existence is equivalent to the two split laws at that adjacent cut, since the identity and fixed-action conditions are already part of the underlying theory. At cut zero these conditions already hold in \(V\). By §1 the remaining extensions are equivalent to the whole family \(\mathrm{Split}\).

It follows that the category of strict cubical \(V\)-algebras, with strict maps preserving the given operations, is isomorphic over the underlying globular structures to the category of \(V+\mathrm{Split}\)-algebras. No extra choice of a filler is introduced by (9.2). Consequently their free algebras on pasting diagrams are exactly the free algebras constructed in §§2–8.

This gives the requested natural algebra class. It packages the extra condition as a universal cubical composition property while retaining the specified directed higher completion. It makes no additional claim that this completion is obtained by iterated enrichment in the ordinary lax Gray tensor.

## 10. Scope of the answer and verification

The proof works with the new charge table even if some split schemas are omitted: the existing equations still preserve charge, and fewer allowed replacements preserve the same directedness invariant. In particular it proves the left-only and degree-at-most-six assertions directly. For these two effective selections, the finite equation enumeration is still effective.

The full family itself is admissible, substitution-closed, and whiskering-closed. Therefore the negative alternatives in Q1 do not arise. This does not assert that arbitrary admissible equation sets can be united: the proof verifies the entire particular split family with one common invariant.

The accompanying `verify_inner_split_family.py` uses only the Python standard library. It checks polynomial identities by exact sparse-polynomial arithmetic, including:

- both distributivity identities for the square charges;
- the \((2,2)\), \((3,2)\), and \((2,3)\) seed balances;
- equality of all five double-seed route charges;
- the top correction (4.8);
- the exceptional outer formula with independent passive unary charges;
- the declared unit-branch route balances;
- positivity of the proper-call polynomials;
- window separation and color behavior for a finite exhaustive integer test range.

It also confirms that leaving the old double-auxiliary charge equal to two gives the nonzero residual \(r-1\), and that extending the proper \(J\) polynomial to a unit branch by zero substitution gives the wrong value. These are checks that detect the two identified mistakes in a naive extension of the one-rank argument.

The recorded run in `inner-split-family-verification.json` passed all 33 symbolic identities, positivity checks for nine proper-head polynomial forms, 78,732 window comparisons, 512 positive-overlap checks, and 2,883 surrounding-color-context comparisons. The window range uses operand charges from zero through eight, both split directions, and integer and half-integer cuts across each interval, with translations zero and three.

The proof of arbitrary dimensions, arbitrary substitutions, and termination of the decision procedures is the induction above. The finite checks support its algebraic calculations; they are not used as a substitute for that induction.

## References and source versions

All repository references below are pinned to commit `c2cdef046006f3bc3dab12db61bed38d969599b3`, the commit specified in the question.

- **[P]** [An explicit all-degree presentation of free higher categories with directed interchange][P], Researcher Response 1, §§1–4: constructor and relation tables, guards, argument bounds, finite layers.
- **[r5]** [Round 5][r5], Responses 8–12: the degree-four grading, window proof, seeds, raising recursion, unit specializations, and quotient checks. Responses 13–34 supply the established degree-five directedness result.
- **[r6]** [Round 6][r6], (K47)–(K50): the established admissibility properties of \(T_{12}\).
- **[r8]** [Round 8][r8], Response 1: the least pasting profile, unit reflection, and the fact that guarded equations add no extra identifications on the relevant free tables.
- **[r9]** [Round 9][r9], Responses 3–4: the earlier power-law regradings, the fixed-high-degree full subdivision theorem, and the consecutive-rank correction.
- **[r10]** [Round 10][r10], Responses 3 and 8: the decision procedures and corrected independent degree-four switch convention.

[P]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1
[r5]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md
[r5-windows]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md#directedness-in-every-degree-above-five
[r5-guards]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md#quotient-equations-and-the-window-induction
[r6]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md
[r8]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md
[r8-min]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md#the-minimum-on-pasting-diagrams
[r9]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md
[r9-full]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md#full-subdivision-at-a-high-fixed-cut
[r10]: https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified at construction level (proof read against [P], [r5], [r9]; not re-derived line by line).** `tools/researcher-checks/inner-split-family/verify_inner_split_family.py` re-run (Python 3, `-I`): status passed (33 symbolic identities, positivity of the proper-head polynomials, 78,732 window comparisons, 512 positive-overlap checks, 2,883 surrounding-color contexts).

1. **Q1 yes: V + Split is admissible in every dimension, with decidable equality and reachability.** The key step is a simultaneous grading: the charge of an inner square I_d(U, V) is μ_{d−1}(U)·μ_{d−1}(V), which is additive in each argument, so both split laws preserve charge (the same mechanism as the in-house dimension-3 weight n(F)·n(G)). Auxiliary heads get explicit charges (table §3.2), unit branches are evaluated before charging (§3.3), and the double-variation seed is corrected (checked by the script: the naive charge 2 leaves residual r − 1). Positivity and conservation on faces give requirement 2 and the finite layers; the window argument of [r5] goes through because the split replaces one interval by two overlapping intervals of the same color (§6.2, overlap b > 0), so directedness (requirement 3) survives. Requirement 4 holds because every split is already true in the Gray and strict quotients (§5). Consistent with the known results: Split is not T₁₂-valid ([r9] Response 2), so this is not an instance of (K73); the S_{d,p} laws of [r9] Response 3 are all admitted by f(m) = m, which is the degree-5 part of this charge; non-union-closure ([r9] Response 4) is not contradicted, since one common invariant covers this particular family.
2. **Q2: a natural algebra class.** V + Split-algebras are exactly the V-algebras whose interchangers at each cut extend to strict sesquifunctors from the universal square sesquicategory 𝒬(C, D), i.e. the interchanger is functorial in each variable, as in a Gray category, at every cut. Correct (§9.1 is a generators-and-relations presentation; §9.2 identifies extension with the two splits at each cut).
3. **Q3:** the left-only family and the degree ≤ 6 restriction are admissible by the same proof.

**Bearing on S48 (split marks removed).** The decision rested on three points: the "forced finite list" premise was false, general equational marks are uncheckable, and `ord`/`iord` cover every use. This answer does not reopen the first two. It removes the obstacle to **option C** in `split-marks-review.md` §5: there is now one canonical admissible theory between V and the Gray quotient, V + Split, with a natural description (interchangers functorial in each variable at every cut) and decidable acceptance. Under that section's own criterion, C is added as one mark only if a development or a named model class needs a hypothesis strictly between V and `iord`. That remains for the S48 owner to decide. Nothing in the removal itself is invalidated.
