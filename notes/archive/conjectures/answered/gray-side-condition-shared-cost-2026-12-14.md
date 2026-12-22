# The cost of deciding a Gray-shaped CaTT side condition on shared terms

*A self-contained problem in the complexity of higher-categorical word problems.*

**What we are asking for.** A type theory for lax higher categories accepts a coherence when two cells of a free strict Gray-enriched category, given as images of terms, are equal (or are the two faces of the total cell). Terms are stored with sharing, so a term of size s can denote a cell whose Steiner support has size exponential in s. We ask for the exact complexity of this test on shared terms, in every dimension and every pasting diagram: a deterministic polynomial-time algorithm, or a reduction showing that one would give a deterministic polynomial-time algorithm for a problem not known to have one (polynomial identity testing for non-commutative or set-multilinear circuits being the candidate).

## 1. Setting

**Pasting diagrams and free models.** Let Γ be a finite globular pasting diagram, written uniquely as a wedge of suspensions Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ. λ is Steiner's chain-complex functor, ⊗ the tensor product of augmented directed complexes, ν Steiner's ω-category functor (R. Steiner, *Omega-categories and chain complexes*, HHA 2004). The free strict Gray-enriched category 𝔉(Γ) has objects aᵢ and homs 𝔉(Γ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), composed by the canonical isomorphisms of tensors. A k-cell of a hom is a table x = (x₀^±, …, x_k^±) of non-negative integer chains on the Steiner basis (tensors θᵢ₊₁ ⊗ … ⊗ θⱼ of cells of the Θ's) with the usual boundary conditions. These complexes are loop-free with unital basis, so a cell is determined by its table, and two cells of one dimension with the same closed support are equal.

**Terms.** Terms are those of CaTT (Finster–Mimram, arXiv 1706.02866): variables, and coh_{Δ, t →_A u}[σ] with Δ a pasting context, t, u terms over Δ, σ a substitution into Δ. Each term over a pasting context Γ has an image ⟦t⟧ ∈ 𝔉(Γ): a variable goes to its generator; coh_{Δ,B}[σ] goes to the image under the Gray functor 𝔉(Δ) → 𝔉(Γ) induced by σ of the cell c_{Δ,B} below. Write τ_Δ for the total cell of 𝔉(Δ) (the tensor of the composites of the Θᵢ).

**The side condition SC(Δ, t →_A u).** Either
- (coherence) ⟦t⟧ = ⟦u⟧ and Var(t : A) = Var(u : A) = Var(Δ), with c = identity; or
- (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, with c = τ_Δ.

Var(t : A) is the set of variables occurring in t or A; on derivable terms it is the set of variables in the closed support of ⟦t⟧.

**Shared input.** A term is given as a DAG (a straight-line program): a node is a variable or a coh whose head (Δ, t, u) and argument entries are earlier nodes. Size s is the number of nodes plus the total size of the pasting contexts. The question is the cost of deciding SC for one head, given the DAG of its endpoints and of all heads below, when every head below is already known to be accepted.

## 2. What is known

- **Explicit supports are exponential.** A term of DAG size O(n) can have support of size 3ⁿ, and source chains of size C(n, k). So computing tables explicitly is exponential.
- **An implemented symbolic method.** Supports kept as unions of products ("boxes") of factor supports, with an exact cover check, run in about n⁶ on n-fold wedges in practice. The cover check for general box unions is coNP-hard, so a polynomial bound needs that the supports occurring on valid terms are better behaved (for example, that residuals of molecule supports are molecule supports). No such bound is proved.
- **On one hom** (n = 1) 𝔉(Γ) = ν(λΓ) and SC is CaTT's variable test, which is polynomial.
- **An observation (not checked by a referee).** Fix the hom 𝔉(Γ)(a₀, aₙ). Each chain x_k^± of a cell lies in λΘ₁ ⊗ … ⊗ λΘₙ, so it is a set-multilinear polynomial with one variable block per factor, taken in the fixed factor order. Whiskering multiplies by a chain of a neighbouring block interval, and the tensor of cells multiplies chains on consecutive block intervals, so the tables of images might be computed by circuits whose product gates only join consecutive intervals. These are non-commutative (ordered) set-multilinear circuits of degree ≤ n. If that holds, equality of images is polynomial identity testing for such circuits, so it is in coRP (evaluate at random points; for set-multilinear polynomials commutative evaluation is faithful). Nested products such as P_k = a_k P_{k+1} a′_k + b_k P_{k+1} b′_k have exponential rank across the middle cut, so read-once (ROABP) methods do not apply directly. Two points of this are unverified: that substitution along σ acts on tables through such circuits (a Gray functor 𝔉(Δ) → 𝔉(Γ) induced by σ is determined by the images of generators, but its action on chains is not obviously linear), and that the Var condition and the operation clause reduce to the same kind of test.
- **Related.** Polynomial identity testing for non-commutative formulas and ABPs is deterministic polynomial (Raz–Shpilka 2005); for non-commutative circuits of polynomial degree it is in coRP (Bogdanov–Wee 2005) and deterministic polynomial time is open. Word problems for compressed words (straight-line programs) are polynomial (Plandowski; Lohrey's survey, 2012).

## 3. Questions

**Q1 (main).** Over all finite pasting diagrams and all dimensions, what is the complexity of deciding SC(Δ, t →_A u) on shared input? Specifically:
1. Is it in deterministic polynomial time? If yes, give the algorithm.
2. If not known, is it polynomial-time equivalent (in either direction) to polynomial identity testing for non-commutative set-multilinear circuits of polynomial degree? A reduction from that problem to SC would show that a deterministic polynomial algorithm is not expected without a breakthrough. A reduction to it would put SC in coRP.

**Q2 (the key structural step).** Is the image ⟦t⟧ of a shared term computable, in time polynomial in s, as a family of ordered set-multilinear circuits for its chains (one per dimension and sign) on the Steiner basis of the target hom? If not, what is the right succinct representation of images of shared terms?

**Q3 (fallback).** Q1 for n ≤ 2 summands with positive-dimensional Θᵢ, or for terms of fixed dimension.

## 4. What counts as a solution

A complete answer to Q1 (an algorithm, or reductions both ways to a named problem); or Q2 with its consequence for Q1; or Q3.


# Researcher Response 1

## The shared Gray side condition: circuit compilation and deterministic restricted algorithms

## 0. Results and scope

This note answers Q2 affirmatively and proves both alternatives in Q3 of the supplied problem. It also proves the upper-reduction direction in Q1.

Under the stated interpretation of substitutions as strict Gray-enriched functors, and the promise that the terms are well typed and every lower head is accepted:

1. **Every chain of every shared term's image has an ordered set-multilinear arithmetic circuit constructible in deterministic polynomial time.** The construction uses \(O(s^2)\) gates for all declared top chains. All tables require \(O(s^4)\) gates with explicit head types, or conservatively \(O(s^6)\) using just head endpoints and a finite stack of substitutions. No expanded substituted term is required.
2. There is a deterministic polynomial-time many-one reduction
   \[
   \mathrm{SC}\leq_m^P
   \mathrm{PIT}_{\mathrm{ordered\ set\text{-}multilinear}},
   \]
   with output degree at most \(n\), where \(n\) is the number of suspension summands in the queried context. In particular, **SC is in coRP**. The **operation clause itself is decidable in deterministic polynomial time**; only the coherence equality requires the remaining PIT call.
3. **SC is in deterministic polynomial time when the queried context has at most a fixed number \(r\) of positive-dimensional \(\Theta_i\)**, including \(r=2\). Lower heads may have unrestricted factor counts and dimensions.
4. **SC is in deterministic polynomial time when the queried endpoints have fixed global dimension \(e\)**. Lower heads may again have unrestricted dimensions. The bound is \(s^{O(e+1)}\).

These results meet the supplied note's Section 4 completion criteria through both Q2 and Q3.

The unrestricted assertion \(\mathrm{SC}\in P\), and a reverse reduction from arbitrary ordered set-multilinear PIT to SC, are **not proved here**. Consequently, this note does not claim an exact unrestricted complexity classification or PIT-completeness. The remaining issue in Q1 is distinguished from the two structural gaps that are closed below.

The complexity theorems are proved here. The published inputs are Steiner's chain-complex equivalence, his tensor formula and distinct-basis-summand theorem, the raw syntax of CaTT, and standard polynomial identity testing results. Exact references appear in Section 13.

## 1. Input, dimensions, and polynomial encoding

### 1.1 The actual head syntax

A coherence term has the raw syntax
\[
v=\operatorname{coh}_{\Delta,B}[\sigma],
\qquad B=t\to_Au.
\]
The nested type \(A\) is part of the raw head. Types are inductively \(\star\) or an arrow \(p\to_Cq\); every term written in these types is part of the term DAG. This is the syntax in Finster–Mimram [F, Sections II-B and IV-A]. Section 6 also supplies a polynomial construction using only the head endpoints, so omitting this annotation in an implementation does not create a table-compilation gap.

Keep the question's size \(s\): term records plus explicitly supplied context sizes. There are at most \(s\) heads. Each substitution has at most \(s\) entries. The maximum declared dimension is at most the maximum context dimension plus the number of coherence records, hence at most \(s\): following a coherence's head endpoint lowers dimension by one and follows an earlier DAG reference. Consequently, explicitly recording every arrow in each head type and every argument reference adds at most \(O(s^2)\) records. Terms in those types are already counted as term records.

Each term record is assigned an ambient context, and each variable reference names its declaration. If a storage implementation reuses one raw expression under several ambient contexts, qualify the references by context first; there are polynomially many explicitly used pairs. The concrete \(O(s^4)\) bound below uses the usual context-qualified DAG. Polynomial time is unaffected by this administrative qualification.

The decision problem here is the promised side-condition problem. It does not include checking an arbitrary untyped encoding for derivability.

### 1.2 Global dimension versus hom degree

A term of global dimension \(d\geq1\), from outer vertex \(a_p\) to outer vertex \(a_q\), denotes a hom cell of declared dimension \(d-1\) in
\[
K_{(p,q]}=\bigotimes_{i=p+1}^{q}K_i,
\qquad K_i=\lambda\Theta_i.
\]
Write \(T_v\) for its chain in degree \(d-1\). “Top” will always mean this declared degree. If an image is an identity at a positive declared hom degree, its top chain is zero.

There is one necessary exception: a global identity 1-cell has a degree-zero hom chain equal to \(1\) in the empty tensor, the unit complex. It does not have top chain zero.

Global 0-terms are variables and are handled by their declaration identities. Outer vertex data are retained separately from the chain tables.

For a point context, identities are computed directly. Taking its total cell to be the point makes the operation clause inapplicable in positive dimension. If the empty-tensor convention instead supplies the identity arrow, the overlapping clauses select that same identity. This convention does not change the complexity or denotation used below.

### 1.3 Encoding a chain

Introduce a separate indeterminate \(X_{i,b}\) for each factor \(i\) and each basis element \(b\in K_i\). Encode
\[
b_{p+1}\otimes\cdots\otimes b_q
\quad\longmapsto\quad
X_{p+1,b_{p+1}}\cdots X_{q,b_q}.
\tag{1}
\]
A chain becomes the corresponding linear combination of these monomials.

Every monomial has exactly one indeterminate from every block in \((p,q]\), in the indicated order. Its ordinary polynomial degree is \(q-p\). Its **homological weight** is \(\sum_i|b_i|\); these are different quantities.

Circuit gates have a block interval and a homological weight. Addition preserves both. Multiplication joins adjacent intervals and adds weights. The zero polynomial may have any required interval and weight. The constant \(1\) has empty interval and weight zero.

Commuting the indeterminates loses no information: the block labels uniquely recover the ordered tuple. Thus equality of these commuting polynomials is exactly equality of the chains. No matrix substitution is needed for the final randomized algorithm.

## 2. Substitution acts linearly on every table row

Let \(K,L\) be two of the hom complexes in the question, and let \(H:\nu K\to\nu L\) be the hom functor induced by a substitution.

**Lemma 2.1.** There is a positive augmentation-preserving chain map \(h:K\to L\) such that
\[
H(x)_k^\alpha=h(x_k^\alpha)
\quad\text{for every }k,\alpha.
\tag{2}
\]

**Proof.** Steiner's counit \(\pi_K:\lambda\nu K\to K\) is an isomorphism for a loop-free unital basis [S, Theorems 5.6 and 5.11]. Define
\[
h=\pi_L\,\lambda(H)\,\pi_K^{-1}.
\]
The adjunction identities give \(H=\nu h\). The definition of \(\nu\) on chain maps applies \(h\) to each row, proving (2). Positivity and augmentation preservation are part of being a morphism of augmented directed complexes. \(\square\)

Write a source context as
\[
\Delta=\Sigma\Psi_1\vee\cdots\vee\Sigma\Psi_m
\]
with outer vertices \(c_0,\ldots,c_m\). A substitution assigns
\[
\sigma(c_i)=a_{p_i},
\qquad p_0\leq p_1\leq\cdots\leq p_m.
\]
The map is nondecreasing because adjacent source vertices admit a 1-cell and the target admits no 1-cell from a later outer vertex to an earlier one.

The adjacent source hom has a chain map
\[
h_i:\lambda\Psi_i\longrightarrow
\bigotimes_{j=p_{i-1}+1}^{p_i}K_j.
\]
Strict enriched composition implies that the map of a longer hom is the tensor of the corresponding \(h_i\). If \(b\) is a basis element of \(\lambda\Psi_i\), the suspended variable \(\Sigma b\) has global dimension \(|b|+1\), and
\[
h_i(b)=T_{\sigma(\Sigma b)}.
\tag{3}
\]
Indeed, the counit sends the class of a cell in degree \(|b|\) to that cell's degree-\(|b|\) chain.

Therefore the action on a chain circuit is exact indeterminate substitution:
\[
X_{i,b}\longmapsto T_{\sigma(\Sigma b)}.
\tag{4}
\]
The replacement is linked by reference. Source intervals map to consecutive target intervals, including empty ones, so every multiplication remains ordered and set-multilinear.

If an interval is empty, a degree-zero basis element maps to \(1\), and a positive-degree basis element maps to zero. These conclusions follow from the grading and augmentation of the unit complex.

This proves the linearity statement left unverified in the original note. It does not yet prove the total circuit-size bound: repeatedly copying already substituted full tables would still be an incorrect implementation.

## 3. Explicit factor composites and total cells

Let \(\mu_i\) be the ordinary strict composite of \(\Psi_i\) in \(\nu\lambda\Psi_i\), and put
\[
m_i=\dim\Psi_i,\qquad
P_i=\sum_{b\in(\Psi_i)_{m_i}}b,\qquad
M=\sum_i m_i.
\]
Its top chain is \(P_i\). One can compute all rows of \(\mu_i\) explicitly in polynomial time, without constructing a tensor basis.

For completeness, a direct recursion on a globular pasting diagram \(\Theta\) gives these rows. For a point \(z\), the table is \(([z],[z])\). For
\[
\Theta=\Sigma\Xi_1\vee\cdots\vee\Sigma\Xi_\ell
\]
with outer vertices \(z_0,\ldots,z_\ell\), let \(\iota_i\) denote the degree-raising inclusion of the basis of \(\Xi_i\). Then
\[
(\mu_\Theta)_0^-=[z_0],\qquad
(\mu_\Theta)_0^+=[z_\ell],
\]
and, for \(k\geq1\),
\[
(\mu_\Theta)_k^\alpha
=\sum_{i=1}^{\ell}
\iota_i\bigl((\mu_{\Xi_i})_{k-1}^\alpha\bigr),
\tag{5}
\]
using zero rows above a factor's dimension. This is suspension followed by ordinary strict 0-composition. It also proves that the top chain is the sum of all maximum-dimensional generators.

The total cell of \(\Delta\), when \(m>0\), has hom dimension \(M\), global dimension \(M+1\), and top chain
\[
T_{\tau_\Delta}=P_1\otimes\cdots\otimes P_m.
\tag{6}
\]

For arbitrary cells \(x,y\), with tables zero above their declared dimensions, their tensor cell satisfies
\[
(x\otimes y)_k^\alpha
=\sum_{a+b=k}x_a^\alpha\otimes y_b^{(-1)^a\alpha}.
\tag{7}
\]
For atoms this is [S, Example 3.10]. For general cells, apply the tensor of their classifying maps from globes to that formula; Lemma 2.1 and tensor functoriality preserve it.

Repeated convolution (7), starting with the explicit factor tables, constructs polynomial-size circuits for every row of \(\tau_\Delta\). A straightforward bound over all supplied contexts is \(O(s^3)\) gates.

If \(M>0\), the immediate face of sign \(\alpha\) retains all rows below \(M-1\), replaces both degree-\(M-1\) rows by \((\tau_\Delta)_{M-1}^\alpha\), and has zero higher rows. If \(M=0\), the global faces are the first and last outer vertices. Thus the operation clause's comparison tables are also available in polynomial size.

## 4. Polynomial circuits for all declared top chains

Process the term DAG in topological order.

**Variable.** If \(v=\Sigma b\) is a positive-dimensional variable in the current context, use the corresponding basis indeterminate.

**Coherence clause.** If \(v\) has global dimension at least two, use zero. If it has global dimension one, use \(1\) on its empty hom interval.

**Operation clause.** Use the circuit
\[
T_v=
\prod_{i=1}^{m}
\left(
\sum_{b\in(\Psi_i)_{m_i}}
T_{\sigma(\Sigma b)}
\right).
\tag{8}
\]
Equation (8) follows from (3) and (6). Each sum references earlier argument top circuits, and the factors use consecutive target intervals.

This creates at most \(O(s)\) new gates per term and hence \(O(s^2)\) gates altogether. In particular, a coherence's top circuit never substitutes its endpoint, and an operation's top circuit never copies an endpoint table.

The construction uses a clause label for each accepted lower head. The next section shows how to recover it deterministically, so no extra label is assumed in the input.

## 5. Accepted lower heads can be classified exactly

### 5.1 A coefficient fact

For a loop-free unital based complex, every row of every cell table is a sum of distinct basis elements [S, Theorem 6.2(iii)]. Thus row coefficients are in \(\{0,1\}\), and differences of rows have coefficients in \(\{-1,0,1\}\).

This applies to the factor composites, the tensor complexes, their cell images, and cells obtained by positive augmentation-preserving chain maps.

### 5.2 Constructing a separating basis tuple

An accepted operation head must have global output dimension \(M+1\) and the outer boundary of \(\tau_\Delta\). If these conditions fail, its accepted clause must be coherence.

Suppose \(M>0\). Choose \(j\) with \(m_j>0\). The explicit differential \(\partial P_j\) is nonzero. To see this directly, regard each maximum-dimensional generator of \(\Psi_j\) as an edge from its source to its target in dimension \(m_j-1\). The order defining a globular pasting diagram makes this a finite acyclic directed graph. A minimal vertex incident as a source has an outgoing edge and no incoming edge, so the sum of edge boundaries is nonzero.

Choose \(b_j\) with coefficient \(\delta\neq0\) in \(\partial P_j\). By Section 5.1, \(\delta\in\{-1,1\}\). For each \(i\neq j\), choose a maximum-dimensional basis element \(b_i\) of \(\Psi_i\). Define
\[
\beta=b_1\otimes\cdots\otimes b_m.
\]
Its degree vector lowers only the \(j\)th factor's maximum degree. Hence only the \(j\)th term of the tensor differential can contribute:
\[
[\beta]\,\partial T_{\tau_\Delta}
=(-1)^{m_1+\cdots+m_{j-1}}\delta\in\{-1,1\}.
\tag{9}
\]
All data needed to choose \(\beta\) are explicit factor data of polynomial size.

### 5.3 Recovering the label

Let \(t,u\) be the accepted head's endpoints. Their top circuits have already been compiled because their records precede the application.

Set, in each source factor block, its selected variable \(X_{i,b_i}\) to \(1\) and all other variables to \(0\). Evaluation then extracts exactly the coefficient of \(\beta\). Compute
\[
T_u(\beta)-T_t(\beta)\pmod2.
\tag{10}
\]

If the head was accepted by coherence, its endpoints are equal and (10) is zero. If it was accepted by operation, the table boundary equation and (9) make (10) equal to one. This distinguishes the two possibilities exactly under the acceptance promise.

For \(M=0\) and a non-point context, the operation's endpoints are distinct outer vertices, while coherence has equal endpoints; compare the variable declarations directly. Point contexts use the identity convention of Section 1.2.

Thus top compilation and label recovery form a single deterministic induction over the DAG. No probabilistic error can enter a lower head's interpretation. This classifier is not a validity checker for arbitrary unaccepted lower heads; that task is outside the input promise.

## 6. All lower rows without repeated substitution

This is the step that controls sharing.

Let
\[
v=\operatorname{coh}_{\Delta,B}[\sigma]
\]
have global dimension \(d\). For every \(0\leq k\leq d-2\), the explicit nested type \(B\) names its global \((k+1)\)-source and target before substitution. Call these terms \(b_k^-\) and \(b_k^+\).

At \(k=d-2\) they are the immediate head endpoints. At the next degree they are the endpoints written in the base type \(A\), and so on. They are input term records, not newly expanded terms.

**Lemma 6.1.**
\[
\llbracket v\rrbracket_k^\alpha
=h_\sigma\bigl(T_{b_k^\alpha}\bigr).
\tag{11}
\]

**Proof.** The degree-\(k\) row of a hom cell is the top chain of its hom \(k\)-face, equivalently its global \((k+1)\)-face. Well-typing names that face by \(b_k^\alpha[\sigma]\). Lemma 2.1 gives (11). \(\square\)

Compile (11) by copying the already compiled **top** circuit of \(b_k^\alpha\) once and replacing its basis indeterminates according to (4). Memoize the copy by original gate ID so each original gate is visited once. The replacement argument top circuits are referenced without copying. The result is an ordinary arithmetic circuit, not a circuit with an unevaluated substitution operation.

The two top rows are both \(T_v\). Variable rows come directly from the variable's globular source and target declarations. Outer vertices come from the zero-dimensional endpoints of the type and the object part of \(\sigma\).

The construction never copies a previously compiled full table. Therefore:

- the reusable collection of top circuits has \(O(s^2)\) gates;
- there are \(O(s)\) rows per term and \(O(s)\) terms;
- a single row adds at most \(O(s^2)\) gates;
- all tables together add at most \(O(s^4)\) gates.

All gates remain ordered set-multilinear by Section 2. The dimensions, variable-block labels, substitutions, and gate references have polynomial bit length.

### 6.1 A version using only head endpoints

The same conclusion holds if the full nested type is omitted. This gives a direct algorithm for the question's literal \((\Delta,t,u)\) head notation.

To obtain a global \(e\)-face of a term \(v\), where \(1\leq e<\dim v\), keep a current term record and a stack of substitutions. While its dimension exceeds \(e\), take its source if the current dimension is greater than \(e+1\); on the final step use the desired sign. At a variable, follow the indicated globular boundary declaration. At a coherence application, follow its indicated head endpoint and prepend its substitution to the stack. Globularity justifies choosing source faces before the final sign.

Dimension decreases at every step. At termination there is an original term \(w\) of dimension \(e\), together with at most \(s\) original substitution records, assigning successive context variables to terms in the next context. Their composite sends \(w\) to the required face. No substitution entry has been expanded.

Let these maps run from contexts \(C_0\) through \(C_\ell=\Gamma\), in the semantic direction, and call them \(\sigma_1,\ldots,\sigma_\ell\). For every adjacent-factor basis element \(b\) of \(C_i\), let \(R_i(b)\) be the circuit for its image in the final context under the remaining maps. Initialize \(R_\ell(b)=X_b\), and work backwards:
\[
R_{i-1}(b)
=\operatorname{Subst}\!\left(T_{\sigma_i(\Sigma b)},R_i\right).
\tag{11a}
\]
Here \(\operatorname{Subst}\) clones only the indicated circuit from the immutable collection of top circuits, memoizing by original gate ID within the call. When it reaches a basis leaf \(c\), it returns the already constructed root \(R_i(c)\); it does not traverse or copy that replacement circuit. Finally return
\[
\operatorname{Subst}(T_w,R_0).
\tag{11b}
\]
Equations (3)–(4) prove this is the composite chain map applied to the face's top chain.

There are at most \(s\) maps and at most \(s\) basis elements per context. Each clone visits at most \(O(s^2)\) original top gates. Thus one face adds at most \(O(s^4)\) gates, and all \(O(s^2)\) table rows add at most \(O(s^6)\). Previously constructed replacement circuits are linked by reference, so this is an additive bound over maps, not repeated expansion.

Compose the finite outer-vertex maps alongside the replacement arrays to label intervals. They remain nondecreasing, so the ordered set-multilinear property is preserved. Global 0-faces require only these finite vertex maps. Dimensions and outer endpoints can already be computed in the top pass: a higher coherence inherits the outer endpoints of a head endpoint through its substitution's object map, and a dimension-one coherence uses its head's two 0-terms.

**Theorem 6.2 — Answer to Q2.** On the stated shared input, every image table is constructible in deterministic polynomial time as a family of ordered set-multilinear circuits, one per degree and sign. Their degree is the length of the relevant target hom interval, at most \(n\). The conservative bound is \(O(s^6)\); the explicit-type version improves it to \(O(s^4)\).

Neither construction requires instantiated types or instantiated endpoint terms to have been expanded.

## 7. The exact reduction from SC to PIT

### 7.1 The variable clause

Compute syntactic free-variable sets as bitsets:

- a variable contributes its own declaration;
- a coherence application contributes the union of the bitsets of its substitution entries;
- an arrow type contributes the variables of its endpoints and base type.

The head's variables are bound. Consequently,
\[
\operatorname{Var}(t:A)
=\operatorname{FV}(t)\cup\operatorname{FV}(A)
\]
is computable in polynomial time. No semantic support expansion is involved. The free-variable rule is also stated in [F, Section IV-A].

If the implementation omits \(A\), its free-variable set can also be recovered without expanding it. Use Section 6.1 to describe the two faces at each type level as a term and a substitution stack. For syntactic substitution,
\[
\operatorname{FV}(w[\sigma])
=\bigcup_{x\in\operatorname{FV}(w)}
\operatorname{FV}(\sigma(x)).
\]
Compose these finite bitset maps along the stack and take the union for the faces at all type levels. There are polynomially many sets of at most \(s\) variable declarations. This supplies the same \(\operatorname{FV}(A)\) on the well-typed input promise.

### 7.2 Equality and face tests

First compare declared dimensions and outer vertices exactly. For compatible cells, subtract corresponding chain circuits.

Because the candidate endpoints \(t,u:A\) are parallel, the coherence equality needs only their top hom chains: the lower rows are already fixed by \(A\). Comparing their entire tables would also be correct.

The operation clause compares \(t\) and \(u\) with the full tables of the two faces of \(\tau_\Delta\). Comparing only top chains here would be insufficient unless their lower boundaries had separately been checked.

Global 0-cell comparisons are direct variable comparisons.

An explicit example shows why the operation clause needs lower rows. Let \(\Theta\) consist of a 3-globe
\[
\beta:\alpha\Rightarrow\alpha',
\qquad \alpha,\alpha':f\Rightarrow f',
\qquad f,f':x\to y,
\]
followed by \(g:y\to z\), and let \(\Gamma=\Sigma\Theta\). The total cell's hom table is
\[
(x,z),\quad(f+g,f'+g),\quad(\alpha,\alpha'),\quad(\beta,\beta).
\]
The negative face has top chain \(\alpha\), as does the variable \(\Sigma\alpha\). But the latter's lower rows are \((x,y)\) and \((f,f')\). Replacing \(\alpha\) by \(\alpha'\) gives the same failure for the positive face. These candidate endpoints are parallel and have the same outer global vertices as the total faces; both top-chain comparisons succeed and the operation clause still fails.

### 7.3 The operation clause is deterministic polynomial time

Theorem 6.2 supplies the required polynomial subtraction-free ordered set-multilinear compiler. It uses the zero-or-one row coefficients from [S, Theorem 6.2(iii)], and the tensor-cell formula from Example 3.10, extended to arbitrary cells by applying the classifying maps from globes.

#### 1. Coefficients of a total-cell row

Let the total hom cell be \(\tau=\mu_1\otimes\cdots\otimes\mu_n\), with explicit factor tables \(\mu_i\). Fix a row degree \(k\) and sign \(\alpha\). Repeated tensor convolution gives

\[
\tau_k^\alpha
=\sum_{d_1+\cdots+d_n=k}
\mu_{1,d_1}^{\alpha}\otimes
\mu_{2,d_2}^{(-1)^{d_1}\alpha}\otimes\cdots\otimes
\mu_{n,d_n}^{(-1)^{d_1+\cdots+d_{n-1}}\alpha}.
\tag{O1}
\]

For a target basis word \(w=b_1\cdots b_n\) of total hom degree \(k\), its coefficient in (O1) is therefore

\[
q_w=\prod_{i=1}^n
\left[b_i\in\operatorname{supp}\left(
\mu_{i,|b_i|}^{(-1)^{|b_1|+\cdots+|b_{i-1}|}\alpha}
\right)\right].
\tag{O2}
\]

Here brackets denote the integer zero or one. This membership test needs only the parity of the sum of preceding basis degrees.

#### 2. A two-state weighted calculation

For each basis variable \(X_{i,b}\), define the \(2\times2\) integer matrix \(M_{i,b}^{\alpha}\), with rows and columns indexed by \(r\in\{0,1\}\), by

\[
(M_{i,b}^{\alpha})_{r,t}
=\begin{cases}
1,&t\equiv r+|b|\pmod2\text{ and }
b\in\operatorname{supp}(\mu_{i,|b|}^{(-1)^r\alpha}),\\
0,&\text{otherwise}.
\end{cases}
\tag{O3}
\]

Let \(p\) be the circuit for a candidate chain row of hom degree \(k\), on the same complete target hom interval. Evaluate its ordered circuit over these matrices, respecting the order of every multiplication. From (O2),

\[
\left(p(M^{\alpha})\right)_{0,k\bmod2}
=\sum_w p_w q_w
=\langle p,\tau_k^\alpha\rangle.
\tag{O4}
\]

Every monomial of \(p\) has total hom degree \(k\), so a degree counter is unnecessary in (O3). If using a compiler that does not attach that grading, a conventional \((k+1)\)-state degree counter gives the same polynomial-time result.

The candidate and the total row have coefficients in \(\{0,1\}\). Thus

\[
\boxed{
p=\tau_k^\alpha
\quad\Longleftrightarrow\quad
p(\mathbf1)+\tau_k^\alpha(\mathbf1)
-2\left(p(M^{\alpha})\right)_{0,k\bmod2}=0.
}
\tag{O5}
\]

The left-hand integer in (O5) is exactly the number of basis words belonging to just one of the two supports. This is an exact integer calculation, not a probabilistic fingerprint.

#### 3. Computing the reference count

Write \(c_{i,d}^{\beta}=|\operatorname{supp}\mu_{i,d}^{\beta}|\), directly available from the explicit factor tables. For each requested sign \(\alpha\), start with \(A_0(0)=1\) and all other values zero, and update

\[
A_i(q+d)\mathrel{+}=
A_{i-1}(q)c_{i,d}^{(-1)^q\alpha}.
\]

Then \(A_n(k)=\tau_k^\alpha(\mathbf1)\). The indices need only run up to the sum of the factor dimensions, which is at most the size of the explicit head context. This gives a polynomial calculation of every reference-row count.

#### 4. All requirements of the operation clause

First compare formal dimensions and ambient 0-source/0-target. A failure rejects the operation clause. For the remaining row comparisons, the two faces of \(\tau\) use its original lower rows, and at the immediate face dimension each repeats the appropriate sign row. Apply (O5) to every candidate/reference row pair. All equalities must hold. The zero-dimensional and unit-hom cases are direct finite equality checks.

This decides

\[
\llbracket t\rrbracket=\partial^-\tau,
\qquad
\llbracket u\rrbracket=\partial^+\tau
\]

in deterministic polynomial time, assuming the polynomial Q2 circuit compiler.

#### 5. Bit complexity

Prune identically zero gates structurally and retain only gates leading to the nonzero queried row outputs. In a subtraction-free interval circuit, fixing one path from a gate to an output and one monomial at each nonzero product sibling injects the gate's monomials into the output's monomials. Since the output is a valid cell row, all live gate coefficients are zero or one.

A target basis word chooses at most one basis element from each target factor. Hence every live gate has at most

\[
L=\prod_i|B_i|\leq(s+1)^s
\]

monomials. For a fixed starting state, each word in the two-state calculation follows at most one state sequence. Every scalar and matrix entry appearing during circuit evaluation is therefore at most \(L\), up to the harmless factor two in (O5). Its bit length is \(O(s\log(s+1))\). The number of circuit gates and reference-count updates is polynomial. Thus the algorithm is polynomial in bit complexity, as well as in arithmetic operations.

This leaves only arbitrary endpoint equality in the coherence clause as the potential general derandomization issue; the operation comparison itself needs no general PIT algorithm.

**Theorem 7.1.** The operation clause is decidable in deterministic polynomial time in all dimensions and for all finite pasting diagrams.

### 7.4 One PIT instance for the entire side condition

Perform the deterministic operation test first. If it succeeds, output the zero circuit. If it fails and the variable condition fails, output the constant-one circuit.

In the remaining case, decide the coherence equality. For positive-dimensional endpoints, their common type already fixes the lower rows and outer vertices, so output
\[
G=T_t-T_u.
\tag{C1}
\]
For zero-dimensional endpoints, decide equality of their variable declarations directly and output zero or one accordingly. In every case, \(G\equiv0\) if and only if the side condition holds.

This is a deterministic polynomial-time many-one reduction. The output circuit is ordered set-multilinear and has degree at most \(n\). It works over \(\mathbb F_2\) and over characteristic zero: a nonzero difference of cell rows has a coefficient \(1\) or \(-1\), which remains nonzero modulo every prime. The operation pretest uses exact integer arithmetic before producing the PIT instance.

For comparison, a general way to combine several chain identities into one PIT instance is to extend their intervals to the same interval with fixed padding indeterminates and then sum them with distinct variables in one additional block. The distinct variables prevent cancellation between different comparisons. Multiplying two such aggregates on disjoint copies of their blocks encodes an OR because the polynomial ring has no zero divisors. The exact operation test makes that larger construction unnecessary for (C1).

### 7.5 The randomized algorithm in the bit model

Choose a prime \(p>4(n+1)\) of polynomial magnitude and evaluate \(G\) at independently uniform elements of \(\mathbb F_p\). One can find such a prime by scanning the integers from \(4(n+1)+1\) through \(8(n+1)\) and testing divisibility, in polynomial time.

If SC is true, every evaluation is zero. If SC is false, \(G\) is nonzero over \(\mathbb F_p\), and the polynomial zero-count bound gives
\[
\Pr[G(\mathbf r)=0]\leq\frac{n}{p}<\frac12.
\tag{C2}
\]
The bound is recalled in [RS, Introduction]. Evaluation uses polynomially many operations on \(O(\log(n+1))\)-bit field elements. Independent repetition \(k\) times reduces false acceptance to at most \(2^{-k}\).

**Theorem 7.2 — Upper bound for Q1.** The promised shared-input SC problem belongs to coRP and deterministically reduces to one ordered set-multilinear PIT instance. After deterministic preprocessing, the remaining unrestricted identity test is the equality of the coherence endpoints' top chains.

## 8. A polynomial support bound in fixed hom degree

The ambient degree-\(k\) tensor group can have exponentially many basis tensors even for small \(k\), because its other factors can choose among many degree-zero generators. Valid cell rows obey a stronger restriction.

For a set \(S\) of factor indices, define the chain map
\[
\pi_S:\bigotimes_iK_i\longrightarrow\bigotimes_{i\in S}K_i
\]
by using the identity on retained factors and the augmentation on omitted factors. An omitted positive-degree entry kills a basis tensor. An omitted degree-zero entry contributes \(1\).

The map \(\pi_S\) is positive and augmentation-preserving. Its image of a cell is again a cell in a strong Steiner complex. Every projected row therefore has coefficients in \(\{0,1\}\), by [S, Theorem 6.2(iii)].

**Lemma 8.1.** In one degree-\(k\) row of a cell, a basis tensor is uniquely determined by its positive-degree entries, including their factor indices.

**Proof.** Suppose two distinct supported tensors have the same positive-degree entries, at the factors \(S\). Their degree-zero entries differ at some other factors. Applying \(\pi_S\) sends both tensors to the same basis tensor, giving it coefficient at least two. All coefficients are nonnegative, so cancellation cannot remove it. This contradicts the projected row's distinct-basis-summand property. \(\square\)

Let \(P\) be the total number of positive-degree basis elements of all the factors. At most \(k\) factor entries can have positive degree in a degree-\(k\) tensor. Thus
\[
\left|\operatorname{supp}(x_k^\alpha)\right|
\leq\sum_{j=0}^k\binom Pj
\leq(P+1)^k\quad(k\geq1).
\tag{16}
\]
For \(k=0\), the augmentation condition gives exactly one basis tensor.

The count deliberately includes choices of generators with the wrong total degree or two choices in one factor. It is an upper bound. The valid-cell hypothesis is essential; (16) is false for arbitrary nonnegative chains.

There is also an exact reconstruction statement. Given all projections to at most \(k+1\) factors, first use the projection to the positive factor set \(S\) to determine whether a positive tuple exists. When it exists, the projection to \(S\cup\{j\}\) identifies the unique degree-zero choice at each \(j\notin S\). Hence these projections determine the entire row. This supplies an independent finite description of the restriction behind (16).

## 9. Sparse evaluation of the compiled circuits

A small polynomial output does not by itself justify expanding every intermediate expression. Here the required monotonicity gives the missing bound.

All compiled **cell-row** circuits, before forming differences for PIT, use only addition, multiplication, and constants zero and one. Determine structural zero gates bottom-up. In a nonnegative circuit a sum is zero exactly when both summands are zero, and a product is zero exactly when a factor is zero. Prune zero products and restrict attention to gates used by nonzero queried row roots.

**Lemma 9.1.** If such a root has \(B\) monomials, every remaining gate used by that root has at most \(B\) monomials, each with coefficient at most one.

**Proof.** Choose one path from the gate to the root. At each multiplication on that path, choose one monomial of the nonzero sibling gate. These choices extend every monomial of the chosen gate by fixed indeterminates in disjoint factor blocks. Different original monomials have different extensions. All sums and products are nonnegative, so every extension contributes at least its original coefficient to the root. The root has \(B\) monomials with coefficients one. The claimed bounds follow. \(\square\)

Store a sparse polynomial as a sorted dictionary from ordered basis tuples to coefficients. Addition merges dictionaries. At a product, the factor intervals are disjoint, so concatenating a pair of tuples is injective; the number of tuple pairs is exactly the number of product monomials. Lemma 9.1 therefore bounds intermediate work as well as output size.

For \(C\) live gates and tuple length at most \(s\), deterministic dictionary evaluation takes
\[
O\!\left(CB\,s\log(B+1)\right)
\]
tuple-entry operations, with a polynomial bit factor for indices. Apply this to the separate positive row circuits and compare the resulting dictionaries. Do not expand a signed difference circuit.

## 10. Both deterministic algorithms requested in Q3

### 10.1 At most two nontrivial factors

More generally, suppose the queried context has at most \(r\) factors with \(\dim\Theta_i>0\), for fixed \(r\).

A zero-dimensional globular pasting diagram is a single point, so its chain complex has one basis element. Such a factor does not increase the tensor-basis cardinality. Consequently any queried hom has at most
\[
\prod_{\dim\Theta_i>0}|\Theta_i|\leq s^r
\tag{17}
\]
basis tensors across all degrees.

Construct the circuits of Sections 2–6, expand only the required endpoint and total-face row circuits using Section 9, perform the exact variable and outer-boundary tests, and compare dictionaries.

All operations are deterministic and polynomial for fixed \(r\). This includes the question's \(n\leq2\) case and also allows arbitrarily many point factors.

No bound on the contexts or dimensions of lower heads is needed: those heads are handled by the polynomial circuit compiler and the exact classifier of Section 5.

### 10.2 Fixed endpoint dimension

Let the queried endpoints have fixed global dimension \(e\geq1\). Their hom rows have degrees \(k\leq e-1\). Equation (16) gives at most \((s+1)^{e-1}\) supported tuples per nonzero row.

First check the operation clause's dimension. If it is incompatible, reject that clause directly. Otherwise its two total-cell faces have the same endpoint dimension \(e\) and satisfy the same support bound.

Build the general circuits, then expand only those queried row circuits using Section 9. With \(C=O(s^4)\) for explicit types, or \(C=O(s^6)\) for the endpoint-only version, this gives deterministic time \(s^{O(e+1)}\), including all metadata and dictionary operations. Again, the lower heads can have unbounded dimensions.

For \(e=0\), compare variable declarations and, for the operation clause, the first and last outer vertices of a dimension-one total cell.

**Theorem 10.1 — Answer to Q3.** Both the bounded-factor case and the fixed-dimension case admit deterministic polynomial-time decision algorithms on the original shared input.

## 11. What the reduction does and does not establish about general PIT

### 11.1 The exact implication obtained

The proved implication is
\[
\mathrm{PIT}_{\mathrm{ordered\ set\text{-}multilinear}}\in P
\quad\Longrightarrow\quad
\mathrm{SC}\in P.
\]
The reverse implication would require a polynomial construction of valid CaTT terms and accepted lower heads that realizes arbitrary PIT instances. It does not follow from describing cell chains by circuits.

In particular, the resulting cell-row polynomials have coefficients in \(\{0,1\}\) and satisfy boundary, positivity, and augmentation equations. Arbitrary arithmetic circuits have no such obligations. A proposed hardness reduction must prove all of them for its output terms.

### 11.2 Why the interval restriction alone is not a general derandomization

For comparison, general polynomial-output-degree noncommutative circuit PIT reduces to ordered interval set-multilinear PIT.

Given a noncommutative circuit with output degree at most \(D\), create a gate \(G(g,k,i)\) for each original gate \(g\), degree \(0\leq k\leq D\), and possible starting position \(i\). It computes the degree-\(k\) homogeneous part, with its successive letters renamed into blocks \(i,\ldots,i+k-1\).

For constants and input letters the gate is immediate. Addition and subtraction are entrywise. For \(g=ab\), use
\[
G(g,k,i)=\sum_{h=0}^{k}G(a,h,i)\,G(b,k-h,i+h).
\tag{18}
\]
Each product joins adjacent intervals. Truncating higher degrees at internal gates is sound because polynomial multiplication never lowers degree. There are \(O(|C|D^3)\) gates with a direct implementation. Distinct noncommutative words map to distinct block-labelled monomials.

Multiply each output homogeneous part by fixed padding variables in its missing positions and a distinct variable in one additional block; then sum. Distinct tag variables prevent cancellation between parts. The aggregate is zero exactly when every part, and hence the original polynomial, is zero. The converse algebraic reduction simply interprets an ordered circuit noncommutatively. Thus the two arithmetic PIT problems are polynomially equivalent. This is an algebraic statement; it does not prove realizability by cell terms.

### 11.3 The nested example in the original note

For
\[
P_k=a_kP_{k+1}a'_k+b_kP_{k+1}b'_k,
\]
associate both products at every level in the same way, for example to the left. The non-singleton gate intervals then form a nested sequence
\[
[k,2m-k+1]\supseteq[k,2m-k]\supseteq
[k+1,2m-k]\supseteq\cdots.
\]
The circuit is pure set-multilinear in the sense of Raz–Shpilka: any two gate block sets are nested or disjoint. Their deterministic algorithm applies to this family [RS, Definition 7 and Section 3], despite the stated exponential rank across its middle cut.

Accordingly, the example rules out that particular ROABP-width approach, but does not rule out deterministic PIT by other methods. General interval circuits may have crossing intervals, such as \([1,2]\) and \([2,3]\), so this observation does not derandomize the complete compiler output.

The primary literature checked for this investigation still describes efficient deterministic PIT for general noncommutative circuits as an open problem [BR, Introduction]. That literature statement is not a hardness result for SC.

## 12. Algorithm and verification summary

The complete general procedure is:

1. Read context-qualified term records, their explicit head types, and argument references. Compute dimensions, outer vertices, and variable bitsets.
2. Compute the ordinary strict factor-composite tables by (5), and the canonical total-cell circuits by (7).
3. Process term records in topological order. Recover each accepted head's clause by Section 5, and build its top circuit by Section 4.
4. Build every required lower row by (11), or by the finite-stack construction (11a)–(11b), referencing the already bounded collection of top circuits.
5. For general SC, first decide the operation clause exactly, then construct the one PIT instance (C1) and use (C2). For the cases of Q3, evaluate the separate positive row circuits sparsely and compare them exactly.

The accompanying executable verification checks finite instances of the tensor formulas, row equations, coefficient selection, projection reconstruction, ordered-circuit substitution, and the matrix operation test. It implements the arithmetic DAG operations completely. It is not a CaTT parser or a proof-assistant formalization of this note.

Run the standard-library-only verifier with Python 3.10 or later:

    python3 verify_gray_shared_cost.py --output gray_shared_cost_verification.json

The delivered run passed every assertion:

| Exact finite check | Number |
|---|---:|
| Validated cells | 2,113 |
| Projected tables | 53,870 |
| Reconstructed rows | 10,434 |
| Substitution/projection equalities | 21,519 |
| Ordered-circuit substitution rows | 9,430 |
| Ordered-circuit operation comparisons | 1,048 |
| Repeated substitutions into one fixed circuit template | 512 |

The 512-map check used an immutable eight-gate template and produced 1,541 target gates, adding at most five gates per map. It checks that replacement roots are referenced without traversing their previously constructed DAGs. Another check confirms the parallel-endpoint counterexample in Section 7.2: both operation top-chain comparisons pass, but the full operation and coherence clauses both fail. Structural zero pruning is checked against a discarded circuit with 32 repeated-squaring steps.

These finite checks support the formulas; the proofs above establish the claims for arbitrary dimensions and arbitrary input DAGs.

The resolved status is therefore:

| Question or gap | Result |
|---|---|
| Is substitution linear on the relevant chain tables? | Yes; Lemma 2.1 and equations (3)–(4). |
| Does shared substitution cause an unavoidable table-circuit blow-up? | No; top circuits plus explicit faces or the finite substitution-stack algorithm give Theorem 6.2. |
| Are accepted-clause tags needed as extra input? | No; Section 5 recovers them deterministically. |
| Variable and operation clauses | Both are decidable deterministically in polynomial time; Section 7 leaves one top-chain PIT instance. |
| Q2 | Affirmative, with polynomial-time circuit construction. |
| Q3, at most two positive-dimensional factors | Deterministic polynomial time. |
| Q3, fixed endpoint dimension | Deterministic polynomial time. |
| Q1, randomized upper bound | coRP. |
| Q1, unrestricted deterministic polynomial time | Not established by this work. |
| Q1, a reverse PIT reduction | Not established by this work; PIT-equivalence is not claimed. |

## 13. Primary references

**[S]** Richard Steiner. *Omega-categories and chain complexes*. Homology, Homotopy and Applications 6(1), 175–200, 2004. [Paper](https://arxiv.org/pdf/math/0403237).

Relevant results: Definitions 2.6, 2.8 and 2.10; Example 3.10; Theorems 5.6 and 5.11; Theorem 6.2(iii); Proposition 7.2. They supply the table semantics, functorial linearity, tensor formula, and distinct-basis-summand property used in the proofs.

**[F]** Eric Finster and Samuel Mimram. *A Type-Theoretical Definition of Weak \(\omega\)-Categories*, 2017. [Paper](https://arxiv.org/pdf/1706.02866).

Relevant parts: Section II-B for the recursive type syntax; Section IV-A for the context/type/substitution indices of a coherence and its free-variable rule.

**[RS]** Ran Raz and Amir Shpilka. *Deterministic Polynomial Identity Testing in Non-Commutative Models*. Computational Complexity 14, 1–19, 2005. [Author-hosted paper](https://www.cs.tau.ac.il/~shpilka/publications/RazShpilka_PIT.pdf).

Relevant parts: the polynomial zero-count bound in the introduction; Definition 7 and Section 3 for pure set-multilinear circuits. The deterministic formula/ABP results are not invoked for arbitrary shared circuits.

**[BR]** G. V. Sumukha Bharadwaj and S. Raja. *Randomized Black-Box PIT for Small Depth +-Regular Non-Commutative Circuits*. FSTTCS 2025. [Paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/html/LIPIcs.FSTTCS.2025.51/LIPIcs.FSTTCS.2025.51.html).

Its introduction records the general deterministic noncommutative PIT problem and the known randomized polynomial-degree result. The present coRP proof uses the explicit faithful scalar encoding (1).

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified (proofs read in full; researcher program re-run).** Q2 yes; Q3 yes in both forms; Q1: in coRP by one deterministic many-one reduction to ordered set-multilinear PIT, and the operation clause and the Var clause are deterministic polynomial. Open: deterministic polynomial time for the coherence equality ⟦t⟧ = ⟦u⟧ of parallel endpoints, and any hardness (reverse) reduction.

Checked:

1. **Lemma 2.1 (substitution is linear on tables).** The hom functor of the Gray functor induced by σ is a strict ω-functor νK → νL between strong Steiner complexes; Steiner's equivalence (Thms 5.6, 5.11) makes it νh for an ADC map h, and νh acts rowwise. On generators h(b) is the degree-|b| chain of the image of the atom, i.e. the top chain of σ(Σb) (zero if that image is a lower identity). Longer homs carry the tensor of the adjacent maps by strict enriched functoriality. So substitution is indeterminate substitution X_{i,b} ↦ T_{σ(Σb)}, and it keeps circuits ordered set-multilinear (σ is monotone on outer vertices). This closes the first unverified point of the prompt's observation.
2. **Top circuits (§4).** Coherence: top chain 0 (identity), or 1 on an empty interval in global dimension 1. Operation: T = Π_i Σ_{b top in Ψ_i} T_{σ(Σb)}, from T_τ = P₁ ⊗ … ⊗ P_m and item 1. O(s²) gates. No endpoint table is copied.
3. **Clause recovery (§5).** The two clauses are exclusive (coherence gives ⟦t⟧ = ⟦u⟧, operation gives ∂⁻τ ≠ ∂⁺τ when M > 0). The coefficient of the chosen β in T_u − T_t is 0 for coherence and ±1 = coefficient of β in ∂P₁ ⊗ … ⊗ P_m for operation (x⁺_{M−1} − x⁻_{M−1} = ∂x_M). Correct, deterministic.
4. **Lower rows (§6).** The degree-k row is the top chain of the k-face, which the type names as a term; one memoized clone of a top circuit per row, leaves linked by reference. O(s⁴) gates with explicit types, O(s⁶) from endpoints only via the substitution stack. Correct; no expanded substituted term.
5. **Operation clause in P (§7.3).** The coefficient of a word in a total-cell row (O2) depends only on a 2-state parity automaton, so ⟨p, τ_k^α⟩ is the (0, k mod 2) entry of p evaluated at 2 × 2 transition matrices in the circuit's multiplication order. Both rows have 0/1 coefficients (Steiner Thm 6.2(iii)), so |p Δ τ_k^α| = p(1) + τ_k^α(1) − 2⟨p, τ_k^α⟩ is an exact test. Bit sizes: the circuits are subtraction-free, and Lemma 9.1 bounds every live gate by the root's monomials, so all values have O(s log s) bits. The parallel-endpoint example (§7.2) showing that top chains alone do not decide the operation clause is correct.
6. **Var clause (§7.1).** Syntactic free-variable bitsets, polynomial (the prompt defines Var syntactically).
7. **Reduction (§7.4) and coRP (§7.5).** After the deterministic tests, SC ⟺ T_t − T_u ≡ 0, an ordered set-multilinear circuit of degree ≤ n with coefficients in {−1, 0, 1}; Schwartz–Zippel over a prime p > 4(n + 1). Correct.
8. **Q3 (§8–§10).** Lemma 8.1 (a supported tensor in a cell row is fixed by its positive-degree entries) is correct: the projection π_S is an ADC map into a strong Steiner complex, so two such tensors would give a coefficient ≥ 2. Hence rows of degree k have ≤ (P + 1)^k terms, and with Lemma 9.1 sparse evaluation is s^{O(e+1)} for endpoints of fixed dimension e. With r positive-dimensional factors the whole hom has ≤ s^r basis tensors. Both deterministic.
9. **§11.2** (general polynomial-degree non-commutative PIT ≡ ordered interval set-multilinear PIT, by position-indexing) is the standard homogenization; correct. So the remaining question is not a restriction of PIT by the interval shape alone: what is special is that the two polynomials are rows of parallel cells (0/1 coefficients, positivity, boundary equations).
10. Program `tools/researcher-checks/verify_gray_shared_cost.py` re-run: all assertions pass, JSON matches.

**Consequences.** E9′ is answered for the operation clause, for bounded width and for bounded dimension (deterministic polynomial), and the general side condition is in coRP. The remaining question is the equality test for parallel coherence endpoints. A literature search (2026-12-14) finds the closest published problem is equality of fixed-length slices of two unambiguous context-free grammars, which is in coRP with deterministic polynomial time open (*Cocke–Younger–Kasami–Schwartz–Zippel algorithm and relatives*, arXiv 2212.03861); the remaining question is of that kind (0/1 polynomials from monotone ordered circuits). Follow-up, as one general prompt: `outbox/gray-side-condition-shared-cost-r2.md`.
