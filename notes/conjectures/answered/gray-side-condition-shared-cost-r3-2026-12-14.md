# Is equality of shared cells in free Gray-enriched categories as hard as unambiguous-grammar slice equality?

*A self-contained problem in the complexity of higher-categorical word problems.*

**What we are asking for.** Terms of a CaTT-style type theory, stored with sharing, denote cells of free strict Gray-enriched categories on globular pasting diagrams. Deciding whether two parallel shared terms denote the same cell is known to reduce, deterministically in polynomial time, to equality of the length-n slices of two unambiguous context-free grammars (n in unary), a problem in coRP whose deterministic complexity is open. We ask for the reverse direction, as one theorem covering all pasting diagrams and dimensions: **a polynomial-time reduction from unambiguous slice equality to equality of parallel shared terms whose heads are all accepted**, or a proof that the term problem is strictly easier (a deterministic polynomial algorithm for it).

## 1. Setting

**Steiner complexes and tables.** λ is Steiner's chain-complex functor, ⊗ the tensor product of augmented directed complexes (∂(x ⊗ y) = ∂x ⊗ y + (−1)^{|x|} x ⊗ ∂y), ν Steiner's ω-category functor (R. Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv math/0403237). For K with a strongly loop-free unital basis, a k-cell of νK is a table (x₀^±, …, x_k^±) of non-negative chains with x_k⁻ = x_k⁺, ∂x_j^± = x_{j−1}⁺ − x_{j−1}⁻, ε(x₀^±) = 1. Rows have 0/1 coefficients (Steiner Thm 6.2(iii)).

**Free models.** A finite globular pasting diagram is Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with outer vertices a₀, …, aₙ. The free strict Gray-enriched category 𝔉(Γ) has homs 𝔉(Γ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). Its total cell τ_Γ is the tensor of the composites of the Θᵢ.

**Terms.** CaTT terms (Finster–Mimram, arXiv 1706.02866): variables and coh_{Δ, t →_A u}[σ], with Δ a pasting context, t, u terms over Δ of type A, σ a substitution into Δ. Each term over Γ has an image ⟦t⟧ ∈ 𝔉(Γ): variables go to generators; coh_{Δ,B}[σ] goes to the image under the Gray functor 𝔉(Δ) → 𝔉(Γ) induced by σ of c_{Δ,B}, where c is the identity on ⟦t⟧ if the head is accepted by the **coherence clause** (⟦t⟧ = ⟦u⟧ and Var(t : A) = Var(u : A) = Var(Δ)) and τ_Δ if accepted by the **operation clause** (⟦t⟧ = ∂⁻τ_Δ, ⟦u⟧ = ∂⁺τ_Δ). Terms are given as a DAG of size s in which every head is accepted.

**Encoding.** Indeterminates X_{i,b} (factor i, basis element b of λΘᵢ); b_{p+1} ⊗ … ⊗ b_q ↦ X_{p+1,b_{p+1}} ⋯ X_{q,b_q}. An ordered set-multilinear circuit has interval-labelled gates; sums join equal intervals, products join adjacent intervals in order.

**EQ.** Given a DAG of accepted terms over Γ and two parallel terms t, u in it, decide ⟦t⟧ = ⟦u⟧.

**USE (unambiguous slice equality).** Given two unambiguous context-free grammars G₁, G₂ and n in unary, decide L(G₁) ∩ Σⁿ = L(G₂) ∩ Σⁿ.

## 2. What is known (all proved)

1. **Circuits for images.** In deterministic polynomial time one builds subtraction-free ordered set-multilinear circuits for every row of every image (O(s⁴) gates). Substitution acts on tables by an augmentation-preserving positive chain map, i.e. by indeterminate substitution X_{i,b} ↦ (top chain of σ(Σb)). The top chain of an operation head is Π_i Σ_{b top in Ψ_i} T_{σ(Σb)}; that of a coherence head is 0 (or 1 in global dimension 1). Every live gate has 0/1 coefficients.
2. **EQ ≤ USE.** For parallel t, u, ⟦t⟧ = ⟦u⟧ iff their top chains agree, and equality of two 0/1 ordered set-multilinear circuits is polynomially equivalent to USE (gates as nonterminals; CYK for the converse). So EQ ∈ coRP. Deterministic polynomial time for USE is open (V. Makarov, *Checking whether two unambiguous context-free grammars describe the same set of strings of length n*, DLT 2025: randomized; Kimelfeld–Martens–Niewerth, ICDT 2025: deterministic for right- or left-linear grammars only, and the general uniform-length case does not convert polynomially to automata).
3. **Deterministic cases.** The operation clause, the Var clause, contexts with a bounded number of positive-dimensional Θᵢ, endpoints of bounded dimension, and equality after the strict collapse 𝔉(Γ) → ν(λΓ) are all deterministic polynomial.
4. **Constraints on realizations.** Nonnegative cycles in positive degree vanish, so the top chains of two parallel cells are never related by strict inclusion. Hence no reduction can map circuits P, Q to top chains R + E(P), R + E(Q) with a common positive background R and positive monomial map E.
5. **Table-level realization.** Every 0/1 ordered set-multilinear P on n blocks (block i with mᵢ letters) is encoded injectively as the top row F_P = τ⁻_{N−1} + ∂[D_P] of a valid cell on the hom ⊗ᵢ (Lᵢ ⊗ Lᵢ) (Lᵢ a path with mᵢ edges, N = 2n), all these cells parallel, where D_P is the downset of top cubes of oriented rank < R = Σ(mᵢ − 1) together with the cubes E(a) = ⊗ᵢ(e_{i,aᵢ} ⊗ e_{i,aᵢ}), a ∈ supp P. F_P has a polynomial signed circuit. A polynomial monotone circuit for F_P would give monotone circuits for complements of supports (a facet pattern of F_P has coefficient 1 − [a ∈ supp P]). Whether F_P, or any other injective encoding, is the image of a polynomial-size accepted term DAG is unknown.
6. **Operation-only terms** realize at least the three-direction Gray cube; their top chains are never zero.

## 3. Questions

**Q1 (main).** Is there a polynomial-time reduction USE ≤ EQ, i.e. a polynomial-time map from pairs of unambiguous grammars (with n in unary) to pasting diagrams Γ with accepted term DAGs and parallel terms t, u such that ⟦t⟧ = ⟦u⟧ iff the slices agree? If not, give a deterministic polynomial algorithm for EQ, exploiting a property of images of accepted terms (for example: positivity of every gate, the coherence-clause constraint that coherence endpoints have full variable support, or the structure of operation heads) that general 0/1 circuits lack.

**Q2.** The same for the operation-only fragment (every head accepted by the operation clause).

**Q3.** Characterize the polynomials that are top chains of images of polynomial-size accepted term DAGs, in terms of circuit classes (for example: exactly the 0/1 ordered set-multilinear polynomials with polynomial monotone circuits whose gates satisfy a stated boundary condition), well enough to decide Q1.

## 4. What counts as a solution

A reduction for Q1 (with proof that the produced heads are accepted), or a deterministic polynomial algorithm for EQ; otherwise Q3 with its consequence for Q1, or Q2.


# Researcher Response 1

## Gray side conditions, r3: lower bounds and accepted-term constructions

**Date:** 14 December 2026.

**Status: partial resolution.** The reverse reduction USE ≤ EQ, a deterministic
polynomial-time algorithm for unrestricted EQ, and the corresponding
operation-only decision question have not been proved. This document does
not meet the attached note's stated completion criterion. It establishes
the results below, including a negative answer to the proposed universal
paired-grid term realization.

## Results and remaining obligations

| Question or construction | Result established here | Location |
|---|---|---|
| Polynomial accepted terms for every canonical paired-grid frontier \(F_P\) | Impossible: a family with size-\(O(m)\) unambiguous right-linear grammars requires term size \(m^{\Omega(\log m)}\) | Part A |
| Pair-dependent common 0/1 baseline plus the same paired-grid update | The same lower bound applies | Part A.5 |
| Fixed-ambient monotone pair encoding into parallel cell tops | Cannot reflect equality under the stated diagonal and monotonicity conditions | Part B.2 |
| Affine encodings into parallel cell tops | Exact positive/negative membership-coordinate form | Part B.3 |
| Equality with a supplied polynomial-size accepted directed filler | Deterministic polynomial time by zero testing the filler's positive top circuit | Part B.4 |
| Effect of the full-variable coherence condition | Equal Gray images have the same minimal pasting support; a full-support identity coherence can be formed there | Part C |
| Repair of known semantic interface equalities | Polynomial typed transport in the full fragment, with explicit boundary DAGs | Part C.3 |
| Polynomial operation-only terms with exponential top support | Constructed in every dimension, with \(2^n\) monomials | Part D |
| Polynomial full-fragment terms beyond polynomial ordered ABP width | Constructed: nested correlated family with flattening rank \(2^r\) | Part E |
| Equality when small structured row circuits are supplied | Deterministic polynomial time, even with different vtrees | Part F |
| Q1: USE ≤ EQ or unrestricted EQ in P | **Unresolved** | Final status |
| Q2: the operation-only decision alternative | **Unresolved** | Final status |
| Q3: a characterization sufficient to decide Q1 | **Unresolved** | Final status |

The new negative result uses Corollary 37 of Guy Van den Broeck's current
author preprint, *Deterministic DNNF Is Not Polynomially Closed Under
Negation*, <https://ucla-starai.github.io/ddnnf-negation/negation-of-ddnnf.pdf>.
The exact theorem and its transfer to accepted terms are stated in Part A.
The source was checked on the date above. The finite-language complement
question that was left open in the earlier r2 discussion therefore cannot
continue to be treated as an available polynomial construction without
addressing this lower bound.

## Setting and conventions

We use the setting of the supplied r3 note. A finite globular pasting
context has the form

\[
\Gamma=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_n.
\]

The hom from its outer vertex \(a_p\) to \(a_q\) is

\[
\nu\!\left(\bigotimes_{i=p+1}^{q}\lambda\Theta_i\right).
\]

All chains have integer coefficients in the stated basis. The positive
cone consists of chains with nonnegative coefficients. Every cell table
row has coefficients in \(\{0,1\}\). A **hom degree** \(d\) corresponds
to global term dimension \(d+1\). Each construction explicitly states
whether its composition index is a hom or global index.

A term DAG counts head contexts, head endpoint terms, types, term
applications, and all substitution entries. Reusing a term means storing
another reference to the same record. It never means copying its unfolded
syntax without charging for that copy. A term construction must verify
literal types as well as semantic table equalities.

We use the r3 assumptions that accepted DAGs of size \(s\) have ordered
monotone row circuits of size \(O(s^4)\), that their positive-degree
complexes have no nonzero nonnegative cycles, and that the stated
paired-grid frontiers are valid parallel cell tables. We do not infer
polynomial term synthesis from a polynomial signed circuit for a table.

The proofs are grouped into Parts A–F. Lemma and equation numbers within
an individual part are local to that part. Complete executable checks and
their recorded results are included in the accompanying archive.

## Part A. A superpolynomial lower bound for paired-grid frontiers


### A.1. Source theorem and scope

The external input is Corollary 37 of Guy Van den Broeck, **Deterministic DNNF Is Not Polynomially Closed Under Negation**, author preprint, Section 5.4, pp. 29–30:

<https://ucla-starai.github.io/ddnnf-negation/negation-of-ddnnf.pdf>

It states that, for arbitrarily large parameters \(m\), there is a binary language

\[
L_m\subseteq\{0,1\}^{N_m},\qquad N_m=O((\log m)^2),
\]

with an unambiguous right-linear grammar of size \(O(m)\), whereas every context-free grammar \(H\) satisfying

\[
L(H)\cap\{0,1\}^{N_m}=\{0,1\}^{N_m}\setminus L_m
\]

has size \(m^{\Omega(\log m)}\). The lower bound allows \(H\) to be ambiguous and to generate arbitrary words at other lengths. Grammar size counts rules and symbols on right-hand sides.

This result turns the complement-extraction observation in r2 into an actual obstruction. The deduction below is a size lower bound for a specified family of semantic cells. It is not a decision lower bound for EQ, and it does not rule out every reduction USE \(\leq\) EQ.

### A.2. The paired-grid frontier and its complement facets

Write \(N=N_m\). For each word position \(i\), let \(L_i\) be the directed two-edge path, with vertices \(v_{i,0},v_{i,1},v_{i,2}\) and edges \(e_{i,0},e_{i,1}\). Use two consecutive copies of each path and put

\[
K=\bigotimes_{i=1}^{N}(L_i\otimes L_i).
\]

The explicit pasting context has size \(O(N)\), and the largest hom degree is \(2N\). Encode a binary word \(a=(a_1,\ldots,a_N)\) by

\[
E(a)=\bigotimes_{i=1}^{N}(e_{i,a_i}\otimes e_{i,a_i}).
\]

As in the r2 construction, let \(B\) be all top cubes of oriented rank less than \(N\), let \(D_P=B\cup E(\operatorname{supp}P)\), and let

\[
F_P=\tau^-_{2N-1}+\partial[D_P].
\]

The established frontier lemma makes \(F_P\) the top row of a valid \((2N-1)\)-cell. For each binary word \(a\), consider the facet

\[
f(a)=v_{1,a_1}\otimes e_{1,a_1}
\otimes\bigotimes_{i=2}^{N}(e_{i,a_i}\otimes e_{i,a_i}).
\tag{1}
\]

Its coefficient is

\[
[F_P]_{f(a)}=1-[a\in\operatorname{supp}P].
\tag{2}
\]

For \(a_1=1\), the facet has a preceding cube of rank \(N-1\), and its succeeding cube is \(E(a)\). For \(a_1=0\), it is an incoming exterior facet. Both cases give (2).

### A.3. A three-state filter extracts the complement with linear overhead

Suppose \(C\) is an ordered monotone arithmetic circuit for \(F_P\), with \(c\) gates. The complement polynomial can be extracted from \(C\) using \(O(c+N)\) gates.

Use three states

\[
Q=\{\mathsf{neutral},\mathsf{remember0},\mathsf{remember1}\}.
\]

The indeterminates already identify their factor positions, so the following transition rules are position-specific without increasing the state count. The initial and accepting state is \(\mathsf{neutral}\).

* At factor position 1, the vertex variable \(v_{1,a}\), for \(a\in\{0,1\}\), moves from \(\mathsf{neutral}\) to \(\mathsf{remember}a\). Every other basis variable has no transition.
* At an odd factor position \(2i-1>1\), the edge variable \(e_{i,a}\) moves from \(\mathsf{neutral}\) to \(\mathsf{remember}a\).
* At an even position \(2i\), the edge variable \(e_{i,a}\) moves from \(\mathsf{remember}a\) to \(\mathsf{neutral}\).
* All transitions not just listed are absent.

Associate to each original variable its \(3\times3\) transition matrix, with that variable as the entry on its unique transition and zero elsewhere. Evaluate the circuit using matrix addition and multiplication. Ordered interval labels ensure that multiplication follows factor order, so the \((\mathsf{neutral},\mathsf{neutral})\) entry is exactly the sum of the monomials of \(F_P\) having the pattern (1). Each accepted word has one transition path.

A scalar on an empty interval is interpreted as that scalar times the identity matrix; zero is the zero matrix. This also covers circuits with empty-interval gates.

A binary arithmetic gate becomes a constant number of scalar gates: nine entries at an addition gate and at most 27 scalar products at a multiplication gate. Thus the overhead is constant. This step uses only nonnegative arithmetic.

Now set the first variable in every matched pair to one and rename the second variable of pair \(i\) to \(X_{i,a}\). On the selected monomials this map is a bijection with binary words. The result is

\[
\overline P(X)=
\sum_{a\in\{0,1\}^{N}\setminus\operatorname{supp}P}
X_{1,a_1}\cdots X_{N,a_N}.
\tag{3}
\]

After the first member of each pair is removed, every gate still uses an interval of the retained word-position blocks, possibly an empty interval.

Finally convert the ordered monotone circuit to a context-free grammar by using a nonterminal for each gate, union productions for sums, concatenation productions for products, the empty word for a positive scalar, and no production for zero. Forgetting the position tag on a terminal yields the ordinary bit \(a\). The grammar generates exactly the support of (3), and its size is \(O(c+N)\). It is unnecessary to prove unambiguity for this deduction, because Corollary 37 lower-bounds even ambiguous complement grammars.

Consequently, for the languages \(L_m\), every ordered monotone circuit for their paired-grid frontier has size

\[
\boxed{c=m^{\Omega(\log m)}.}
\tag{4}
\]

### A.4. Lower bound for accepted term DAGs

Suppose a DAG of accepted terms of total size \(s\) denotes the frontier cell for \(P=L_m\). By the row compiler assumed in r3, its top row has an ordered monotone circuit with \(O(s^4)\) gates. Combining the compiler with Section 3 produces a complement grammar of size \(O(s^4+N_m)\). Corollary 37 gives

\[
O(s^4+N_m)\geq m^{\Omega(\log m)},
\]

hence

\[
\boxed{s=m^{\Omega(\log m)}.}
\tag{5}
\]

Taking a fourth root only changes the positive constant in the exponent. The lower bound applies to the full accepted-term language and therefore also to the operation-only sublanguage. It concerns the entire input DAG, including the contexts and types counted by the row compiler; adding auxiliary accepted heads or different syntactic parenthesizations cannot evade it.

The same conclusion holds when the hard frontier is a boundary row of a higher accepted term: the assumed compiler constructs circuits for every row with the same polynomial bound.

The original right-linear grammar has size \(O(m)\), and \(N_m=O((\log m)^2)\) is supplied in unary. Thus the input to the proposed frontier compiler has size \(O(m)\), while every possible accepted output DAG for these frontiers has superpolynomial size. This is an output-size obstruction, not merely failure of a particular proposed algorithm.

Since \(N_m=O((\log m)^2)\), (5) also gives an exponential lower bound \(2^{\Omega(N_m)}\) in the number of original word positions along this family. The ambient context has only \(O(N_m)\) declarations. The signed frontier formula remains polynomial in the original grammar description by the r2 construction.

### A.5. Pair-dependent common valid baselines do not avoid the bound

The obstruction is not restricted to the canonical rank baseline. Consider the following more general proposed encoding for a pair \((P,Q)\) on the same binary word positions:

1. Choose a common valid \((2N-1)\)-cell with top chain \(b=b_{P,Q}\). The choice may depend on both input grammars and their syntax.
2. Produce valid cells with top rows
   \[
   T_{P,Q}=b+\partial E(P),\qquad
   U_{P,Q}=b+\partial E(Q).
   \tag{6}
   \]

No assumption that the lower rows or the baseline are independent of the input pair is needed. The only relevant baseline fact is that its coefficients are 0 or 1, as is true for a valid cell row.

Set \(Q=\{0,1\}^{N}\), whose unambiguous grammar has size \(O(N)\). For each facet \(f(a)\) in (1),

\[
[\partial E(Q)]_{f(a)}=-1.
\]

Indeed \(E(a)\) contributes negatively there, and the possible preceding cube is not a diagonal encoded cube. Positivity of \(U_{P,Q}\), together with \([b]_{f(a)}\in\{0,1\}\), forces

\[
[b]_{f(a)}=1.
\]

Therefore the other output has

\[
[T_{P,Q}]_{f(a)}=1-[a\in\operatorname{supp}P],
\]

and the identical three-state extraction applies. For \(P=L_m\), the first output in (6) necessarily has term-DAG size \(m^{\Omega(\log m)}\).

Thus **no polynomial accepted-term construction of the form (6) exists for all input pairs**, even with a pair-dependent common valid baseline. The proof also covers a common baseline that is merely a 0/1 chain, whether or not it is supplied as a term. Fixed padding by a basis word can be removed by one-hot restriction before applying the same filter, so it does not change the conclusion.

This includes a construction of two top-dimensional update cells from a common valid source with respective top chains \(E(P)\) and \(E(Q)\): their targets are exactly (6), and a polynomial DAG for the updates would give polynomial row circuits for those targets.

### A.6. What this does not prove

The lower bound does not prohibit arbitrary pair-dependent compensating chains. In particular, if the quantity called a baseline is not itself a 0/1 chain, positivity of the two outputs alone does not force its selected coefficient to be one. The argument must not silently extend (6) to that different situation.

It also does not prohibit an encoding that changes the code \(E\), changes the ambient context in a way that destroys the specified facet readout, or uses a nonlinear transformation whose complement cannot be extracted by a polynomial-size ordered filter and letter map.

Most decisively, the hard input languages here already have unambiguous right-linear grammars, whose equality problem is among the known deterministic cases. A representation-size lower bound for their chosen frontier cells is therefore not a lower bound for deciding USE or EQ. The unrestricted reverse reduction USE \(\leq\) EQ, a deterministic algorithm for EQ, and the operation-only equality problem remain separate obligations.

## Part B. Structural restrictions on encodings


Throughout, a chain is an integer linear combination of the distinguished
basis. The relation `a ≤ c` is coefficientwise comparison, not inclusion of
syntax records. A subchain of a 0/1 chain therefore has coefficients in
`{0,1}`. We use the table definition and the 0/1-row theorem assumed in r3.

### B.1. Equal-boundary subchains of one cell row are equal

**Lemma 1.** Let `c` be the top chain of a `k`-cell in one of the strong
Steiner complexes under consideration, with `k > 0`. If

\[
0\le a\le c,\qquad 0\le b\le c,\qquad \partial a=\partial b,
\]

then `a=b`. Neither `a` nor `b` is required to be the top of a cell.

**Proof.** Keep the lower rows of the table for `c`, and replace its two
identical top rows by

\[
c-a+b.
\]

This chain is nonnegative and has boundary `∂c`; hence the new table is a
cell. If some basis coefficient of `b` is one and the corresponding
coefficient of `a` is zero, the new top coefficient is two. This contradicts
the 0/1-row theorem. Thus `b≤a`. Repeating the argument with `a,b`
interchanged gives `a≤b`. Therefore `a=b`. ∎

For `k=0`, use equal augmentations in place of equal boundaries. The same
replacement preserves augmentation one, so the proof still applies.

This is stronger than the statement that parallel cell tops cannot be
strictly comparable: it applies to subchains that need not individually
admit cell tables.

### B.2. A fixed-ambient monotone encoding cannot reflect equality

Let `W` be a finite word set. Suppose two maps

\[
T,U:\mathcal P(W)\times\mathcal P(W)\longrightarrow K_k^+
\]

have these properties:

1. For every `P,Q`, the chains `T(P,Q),U(P,Q)` are tops of parallel cells
   in the same fixed complex `K`.
2. Both maps are monotone for coefficientwise comparison: if `P⊆P′` and
   `Q⊆Q′`, each output chain for `P,Q` is at most its corresponding output
   chain for `P′,Q′`.
3. Every diagonal pair agrees: `T(S,S)=U(S,S)` for all `S⊆W`.

**Theorem 2.** Under these hypotheses, `T(P,Q)=U(P,Q)` for every `P,Q`.

**Proof.** Put `S=P∪Q` and

\[
c=T(S,S)=U(S,S).
\]

Monotonicity gives `T(P,Q)≤c` and `U(P,Q)≤c`. Parallelism gives equal
boundaries. Lemma 1 therefore gives equality. For degree zero, both tops
are subchains of the one basis vector constituting `c`, with augmentation
one, so equality follows there too. ∎

Consequently, such maps cannot satisfy

\[
T(P,Q)=U(P,Q)\quad\Longleftrightarrow\quad P=Q
\]

on a domain with an unequal pair. This excludes nonlinear monotone
encodings as well as common positive padding and positive bilinear mixing.
For instance, switching the roles of `P,Q` in an expression such as
`A·P+B·Q` does not avoid the obstruction if all three hypotheses hold.

**Exact scope.** The comparison requires one complex and one basis, or
explicit embeddings into one complex that preserve the stated order and
cell tables. It does not apply automatically when a compiler changes the
ambient diagram depending on the input pair. It also does not apply to an
algorithm that inspects a grammar's syntax and makes nonmonotone choices.
For a restricted semantic input domain, the proof requires a diagonal
upper input `S` for each pair; closure under union suffices. A generic
polynomial-time reduction in Q1 is not assumed to meet these hypotheses.

### B.3. Exact form of affine families of parallel 0/1 chains

An affine encoding has the form

\[
F(S)=r+\sum_{a\in S} z_a,\qquad S\subseteq W,
\tag{1}
\]

where `r,z_a` are fixed integer chains in a fixed complex. Suppose every
`F(S)` is the top of a cell and all these cells are parallel.

**Proposition 3.** The supports of the nonzero `z_a` are pairwise
disjoint, every nonzero coefficient of every `z_a` is `+1` or `−1`, and
there is a 0/1 chain `r_fixed` such that

\[
F(S)=r_{\rm fixed}
 +\sum_{a\in S}z_a^+
 +\sum_{a\notin S}z_a^-.
\tag{2}
\]

All displayed summands have disjoint supports. Moreover,

\[
\partial z_a^+=\partial z_a^-.
\]

If the encoding is injective, each `z_a` is nonzero, and both `z_a^+` and
`z_a^-` are nonzero.

**Proof.** At a basis element `b`, (1) is the integer affine function

\[
r_b+\sum_{a\in S}(z_a)_b
\]

with values in `{0,1}` for every subset `S`. If `r_b=0`, the singleton
subsets force every coefficient `(z_a)_b` to be zero or one, and the
subset of all positive coefficients forces at most one to be one. If
`r_b=1`, singleton subsets force every coefficient to be zero or minus
one, and the subset of all negative coefficients forces at most one to
be minus one. Thus each basis coefficient is constant, the membership
bit of exactly one word, or its complementary bit. This proves (2) and
the disjointness assertions. Equal cell boundaries imply `∂z_a=0`.
If `z_a` is nonzero and one of its two signs is absent, it or its
negative is a nonzero nonnegative cycle, which is excluded in the
positive degrees under consideration. In degree zero use augmentation
instead. Injectivity implies `z_a≠0` by comparing `∅` and `{a}`. ∎

This classifies affine encodings, not arbitrary encodings. It identifies
where complementary membership must appear. To turn it into a circuit
lower bound, one must additionally give an efficient way to select and
decode those negative-branch basis elements. An arbitrary choice of one
basis element per word is not automatically a polynomial-size finite
state filter. The paired-grid construction has such a filter explicitly;
the accompanying lower-bound proof uses it.

### B.4. A supplied directed filler makes equality easy

Suppose a promised EQ instance is supplied together with an accepted
term `v` one dimension higher, whose source and target have images
`⟦t⟧,⟦u⟧`. Let `V` be the top chain of `⟦v⟧`, in positive hom degree.

**Proposition 4.**

\[
\llbracket t\rrbracket=\llbracket u\rrbracket
\quad\Longleftrightarrow\quad V=0.
\]

**Proof.** If the endpoint cells agree, the table equation gives `∂V=0`.
The chain `V` is nonnegative, so the absence of nonzero nonnegative
cycles gives `V=0`. Conversely, `V=0` gives equality of the two next
rows. Their lower rows already agree because they are source and target
of a single higher cell. Hence the entire endpoint tables agree. ∎

Zero testing of a nonnegative arithmetic circuit is deterministic and
linear in the circuit size: a sum is zero precisely when both inputs
are zero; a product is zero precisely when at least one input is zero.
The accepted-term row compiler therefore decides this augmented problem
in polynomial time in the supplied DAG size.

In particular, a proposed reduction from USE that always produces a
polynomial-size accepted directed filler also proves USE belongs to P.
It cannot treat the existence of such a filler as a free way to solve
the reverse-realization problem. The claim requires a supplied accepted
term or an equivalent polynomial-size nonnegative circuit for its top,
not just a signed chain filling of the endpoint difference. The integral
contracting homotopy from r2 supplies the latter and does not supply the
former.

For operation-only positive-dimensional fillers the top chain is
nonzero, so the two endpoint images are different. This is consistent
with the accepted interchanger and cube constructors; it is not an
algorithm for arbitrary pairs without a supplied filler.

### B.5. Verification and status

`verify_r3_structural.py` checks the subchain lemma on explicit small
cell tables, checks the affine coefficient classification exhaustively
for small integer vectors, and checks the constant-state complement
filter on paired-grid frontiers. These are finite checks of the
identities used in the proofs, not a proof of any unrestricted
polynomial equality algorithm.

The new restrictions do not resolve Q1, Q2, or the decisive
characterization requested in Q3. They exclude specified construction
classes and distinguish an accepted directed filler from a signed
chain-level filling.

## Part C. Generator support and literal type transport


This note concerns the full accepted-term fragment. Its transport construction uses coherence heads whose denotations are identities. It is therefore not an operation-only result. It supplies no equality test: the semantic equalities used to construct the new coherence heads are hypotheses.

### C.1. Generator support in the ordinary free strict omega-category

Let \(\Gamma\) be a finite globular pasting context and let

\[
C_\Gamma=\nu(\lambda\Gamma)
\]

be its ordinary free strict omega-category. The basis of \(\lambda\Gamma\) consists of the globular generators declared in \(\Gamma\). If \(b\) has positive degree, its differential is its target generator minus its source generator. Define \(\operatorname{cl}(S)\) to be the least set of basis generators containing \(S\) and closed under taking globular source and target generators.

For a cell table \(x\), define

\[
\operatorname{Supp}(x)=
\operatorname{cl}\!\left(\bigcup_{k,\alpha}\operatorname{supp}(x_k^\alpha)\right).
\]

This definition retains internal gluing faces, even when they are absent from the final table rows. It is a set of generators of the original globular context, not the support of a single chain row.

#### Lemma 1. Support is a union under strict composition

For every defined composite \(w=x\mathbin{\#_r}y\),

\[
\operatorname{Supp}(w)=\operatorname{Supp}(x)\cup\operatorname{Supp}(y).
\tag{1}
\]

**Proof.** Above degree \(r\), the rows of \(w\) are sums of the corresponding nonnegative rows of \(x\) and \(y\); hence all their basis generators remain. Below degree \(r\), the rows coincide. At degree \(r\), the source row of \(w\) is \(x_r^-\), its target row is \(y_r^+\), and the only possibly removed row is the common row

\[
m=x_r^+=y_r^-.
\]

Let \(b\) be a basis generator in \(m\) that is absent from the two exterior rows. In particular it is absent from \(x_r^-\). The boundary equation

\[
\partial x_{r+1}^\alpha=m-x_r^-
\]

therefore has a positive coefficient at \(b\). Thus \(b\) is a boundary generator of at least one basis generator in \(x_{r+1}^\alpha\), and that latter generator remains in \(w\). Consequently \(b\in\operatorname{Supp}(w)\). If \(x\) has zero rows above degree \(r\), the same equation says \(m=x_r^-\), so this missing-generator case cannot arise. Closure under lower faces now retains every generator of the removed row. This proves one inclusion; the reverse inclusion follows immediately from the formulas for the rows of a composite. \(\square\)

The argument also works for general positive Steiner tables when closure means closure under chain-boundary incidence; only the globular special case is needed below.

#### Lemma 2. Support under a strict functor

Let \(F:C_\Delta\to C_\Gamma\) be a strict omega-functor, where \(\Delta\) is a globular pasting context. If \(\langle b\rangle\) denotes its generating cell associated to declaration \(b\), then

\[
\operatorname{Supp}(F(x))=
\bigcup_{b\in\operatorname{Supp}(x)}
\operatorname{Supp}(F(\langle b\rangle)).
\tag{2}
\]

**Proof.** Express \(x\) as a strict composite of generating cells. Such an expression exists because \(C_\Delta\) is the free strict omega-category on its globular generators. Apply (1) before and after \(F\). This first proves (2) with the union restricted to the generating cells explicitly used in the chosen expression. Every additional generator in \(\operatorname{Supp}(x)\) is an iterated globular face of one of those generators, because the boundary of a globular generator consists of its source and target generators. Its image is consequently an iterated face of the image of that generator. Taking a face cannot add a generator outside the boundary-closed support. Thus enlarging the union to all of \(\operatorname{Supp}(x)\) does not change it. \(\square\)

This is a statement about the ordinary globular free categories \(C_\Delta\), not an unproved assertion that arbitrary tensor-basis incidence behaves like a globular face relation.

#### Lemma 3. The support of a strict cell is a pasting subcontext

The declarations in \(\operatorname{Supp}(x)\), with their inherited globular source and target assignments, form a globular pasting diagram \(\Gamma_x\) included in \(\Gamma\). Give this diagram its canonical pasting-context declaration order and rename its variables as necessary; the inclusion is then an explicit variable substitution. We do not assume that deleting the other declarations preserves a particular chosen derivation of the original context. The cell \(x\) is the ordinary total composite of \(\Gamma_x\), promoted by identities to the declared dimension if necessary. In particular, two cells of the same declared dimension in \(C_\Gamma\) are equal exactly when their supports are equal.

**Proof.** Induct on the dimension of the ambient pasting context. A zero-cell has the single-vertex support. An identity at an outer vertex has the same single-vertex support.

Otherwise write

\[
\Gamma=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_n.
\]

The ordinary strict hom from outer vertex \(a_p\) to \(a_q\), for \(p<q\), is

\[
C_\Gamma(a_p,a_q)=\prod_{i=p+1}^{q} C_{\Theta_i}.
\]

Represent \(x\) by its tuple \((x_i)_{p<i\leq q}\). By induction the support of each \(x_i\) is a pasting subcontext \(\Theta_i'\subseteq\Theta_i\), and \(x_i\) is its ordinary total at the appropriate identity height. The original generator support of \(x\) is

\[
\{a_p,\ldots,a_q\}\ \cup\!
\bigcup_{i=p+1}^{q}\Sigma\operatorname{Supp}(x_i).
\]

The corresponding pasting subcontext is precisely

\[
\Gamma_x=\Sigma\Theta_{p+1}'\vee\cdots\vee\Sigma\Theta_q'.
\]

Its ordinary total is the tuple of the totals of its factors, hence is \(x\). This also proves uniqueness from the support. All inclusions are inclusions of named generators; no quotient or identification of generator declarations is being taken. \(\square\)

### C.2. Accepted terms do not lose free generators under strict collapse

For a well-typed term \(v:A\) over a globular pasting context, let

\[
\operatorname{Vars}(v)=\operatorname{Var}(v:A).
\]

Thus types and their recursively required boundary declarations are included. This uses the ordinary CaTT raw-syntax convention that the free variables of a coherence application are the free variables of its substitution arguments. The variables of the head context are bound variables.

Let \(\overline v\) be the strict collapse of the Gray denotation of \(v\) to \(C_\Gamma\).

#### Theorem 4. Syntactic support equals strict generator support

For every accepted term,

\[
\boxed{\operatorname{Vars}(v)=\operatorname{Supp}(\overline v).}
\tag{3}
\]

**Proof.** Induct over the accepted term DAG, including the endpoint terms of heads. For a variable declaration, its type variables are exactly its globular boundary closure, proving the base case.

For an application

\[
v=\operatorname{coh}_{\Delta,B}[\sigma],
\]

first consider the selected cell of its head. If the operation clause is used, the strict collapse of \(\tau_\Delta\) is the ordinary total of \(\Delta\), and so has support all declarations of \(\Delta\).

If the coherence clause is used, its selected cell is an identity on a head endpoint \(t\). By the induction hypothesis and the clause's full-variable premise,

\[
\operatorname{Supp}(\overline t)=\operatorname{Vars}(t)=\operatorname{Var}(\Delta).
\]

An identity has the support of the cell on which it is based. Hence the selected cell again has full support. By Lemma 3 its strict collapse is the ordinary total of \(\Delta\), at its declared identity height.

The strict-collapse square commutes with substitution. Indeed the composite of the Gray functor induced by \(\sigma\) with strict collapse is the strict interpretation of the images of the globular generators; by the two free universal properties it factors through the ordinary free strict category on \(\Delta\). Denote the resulting strict functor by \(\overline\sigma:C_\Delta\to C_\Gamma\).

Applying Lemma 2 to the full-support selected cell gives

\[
\operatorname{Supp}(\overline v)
=\bigcup_{b\in\operatorname{Var}(\Delta)}
\operatorname{Supp}(\overline{\sigma(b)})
=\bigcup_{b\in\operatorname{Var}(\Delta)}
\operatorname{Vars}(\sigma(b)).
\]

The final union is exactly \(\operatorname{Var}(v:A)\) by the raw substitution convention, with type dependencies included. \(\square\)

#### Consequence 4.1. Strict-collapse equality has a support test

For terms of the same declared dimension over the same pasting context,

\[
\overline t=\overline u
\quad\Longleftrightarrow\quad
\operatorname{Var}(t:A)=\operatorname{Var}(u:B).
\]

This follows from Theorem 4 and Lemma 3. It is a simpler ordinary-collapse test, not a test for Gray equality. For example, the two boundary paths of a tensor square have the same original context variables and the same strict collapse, while their Gray tables differ.

#### Consequence 4.2. A minimal full-support coherence head is available

Suppose \(t,u:A\) have the same raw type and have equal Gray denotations. Then they have the same variable set \(S\), and \(S\) defines a pasting subdiagram \(\Gamma_S\). Construct its canonical pasting-context presentation and strengthen both terms from \(\Gamma\) to \(\Gamma_S\) by the bijective renaming of their free declarations. The inverse renaming supplies the inclusion substitution back into \(\Gamma\).

The inclusion \(\mathcal F(\Gamma_S)\to\mathcal F(\Gamma)\) is injective on each relevant hom table: its chain map includes the factor bases and therefore includes their tensor bases. Thus the equal denotations remain equal after strengthening. The strengthened terms use every declaration of \(\Gamma_S\). Consequently

\[
\operatorname{coh}_{\Gamma_S,\ t\to_A u}[\mathrm{incl}]
\]

is an accepted coherence term, and it denotes an identity on their common Gray cell.

The construction is polynomial in the input DAGs and context: strengthening is a variable renaming/restriction, not expansion of substituted head bodies. It does **not** determine whether the semantic equality hypothesis holds.

### C.3. Polynomial typed transport in the full fragment

The preceding consequence also handles literal type mismatches, provided the required semantic agreement of the boundaries is known.

#### Inputs

Let \(v\) be a global \(d\)-term. Suppose a desired globular type has been specified by terms

\[
a_j^-,a_j^+\quad(0\leq j<d)
\]

with these properties:

1. For every \(j>0\), both \(a_j^-\) and \(a_j^+\) have the literal raw type \(a_{j-1}^-\to a_{j-1}^+\), with its displayed lower type understood recursively.
2. Their Gray images agree with the corresponding \(j\)-faces of \(v\).
3. The current term v and all its literal face terms, as well as the desired face terms, their types, and their contexts, are supplied as a shared DAG. The size claim below is in this explicit boundary-DAG input size; it does not assume an unproved bound for expansion of an arbitrary inferred type.

At dimension zero semantic equality of vertices is equality of the named vertex declarations, so the zero-dimensional boundary requires no transport.

#### Mixed composition constructors

For global dimensions \(p,q>j\geq1\), use the operation head on a \(p\)-globe and a \(q\)-globe glued along their common \(j\)-face. Call its term constructor \(\operatorname{Comp}_j\). Its output dimension is \(\max(p,q)\). Because \(j\geq1\), this context has a single outer hom; its selected total is the ordinary strict composite in that hom.

Fix the literal endpoints recursively: at output dimension \(j+1\) they are the source \(j\)-face of the first argument and the target \(j\)-face of the second. At larger output dimension, they are the same mixed composition of the corresponding immediate faces, retaining an argument of smaller dimension as that argument itself. This recursion defines matching raw types and operation-accepted heads. There are polynomially many such templates up to dimension \(d\), each with a context of \(O(d)\) declarations.

#### Construction

Start with \(z=v\). For \(j=1,\ldots,d-1\), write \(z_j^-,z_j^+\) for its current literal \(j\)-faces. The previous stages make their lower raw type equal to that of \(a_j^-,a_j^+\). Use Consequence 4.2 to construct identity-denoting coherence terms

\[
\alpha_j:a_j^-\longrightarrow z_j^-,
\qquad
\beta_j:z_j^+\longrightarrow a_j^+.
\]

Replace \(z\) by the explicitly bracketed mixed composite

\[
z\ \longleftarrow\
\operatorname{Comp}_j\bigl(
  \operatorname{Comp}_j(\alpha_j,z),\beta_j
\bigr).
\tag{4}
\]

Its literal \(j\)-source and \(j\)-target are now \(a_j^-\) and \(a_j^+\), and the already fixed lower raw faces stay fixed. The higher faces are the corresponding mixed composites, using the same brackets and head labels. All compositions are well typed by construction. Since \(\alpha_j\) and \(\beta_j\) denote strict identities in the hom omega-category, (4) leaves the Gray denotation unchanged.

After stage \(d-1\), the resulting term has exactly the desired raw type and the same Gray image as \(v\).

#### Size

Maintain the two literal faces in every dimension as shared references. Each mixed-composition application creates at most a polynomial number of lower-face applications using the fixed templates; no substituted head is unfolded. There are \(2(d-1)\) new coherence applications and \(2(d-1)\) mixed composites at the top level.

The coherence contexts are the supports of the prescribed face cells. There are at most \(2d\) such contexts, since the denoted face cells do not change during transport. Memoize strengthening by the pair consisting of an original unbound term record and its target support context. Bound head definitions are retained by reference and are not strengthened again when an application is moved to a smaller ambient context. Repeated restrictions are composed as variable maps, rather than treated as new original expressions. Consequently each record has only polynomially many context-qualified copies. The generic mixed-composition templates, substitution arrays, contexts, and face references all remain polynomial in the supplied DAG size and \(d\).

This proves a polynomial full-fragment transport construction under the stated semantic-equality hypotheses. It does not give polynomial term synthesis from arbitrary compressed cell tables: one still needs a polynomial sequence or DAG of valid compositions and tensor atoms, together with the relevant semantic boundary equalities. In particular, it cannot contradict the frontier term-size lower bound.

### C.4. Dependencies

The categorical ingredients are the ordinary free strict omega-category on a globular pasting diagram, the tensor-to-cartesian strict collapse, and the table formula for composition. The first two are the same inputs used by the r2 strict-collapse theorem. The table formula and atom-generation theorem are in R. Steiner, *Omega-categories and chain complexes*, Sections 2 and 5, <https://arxiv.org/pdf/math/0403237>.

The raw free-variable and substitution conventions are those of Finster–Mimram, *A Type-Theoretical Definition of Weak omega-Categories*, <https://arxiv.org/pdf/1706.02866>. Acceptance of the new identity heads uses exactly the coherence clause in r3; acceptance of the mixed-composition heads uses its operation clause.

## Part D. Operation-only tensors with exponential top support


This note supplies an operation-only family of accepted term DAGs with exponentially many top-chain monomials. It does not decide EQ. It excludes a polynomial-support argument that treats the typed endpoint requirements as preventing exponential tensor supports.

All dimensions in the construction below are **hom dimensions**. A hom \(d\)-cell is a global \((d+1)\)-term. Composition \(x\mathbin{\#_k}y\) is hom composition in direction \(k\), hence global composition in direction \(k+1\). The two factors being tensored occupy consecutive outer intervals.

### D.1. Fixed operation heads for ordinary hom composition

For integers \(d>k\geq0\), fix two mixed composition heads
\[
R_{d,k}(x,z)=x\mathbin{\#_k}z,
\qquad
L_{d,k}(z,x)=z\mathbin{\#_k}x,
\]
where \(x\) has hom dimension \(d\) and \(z\) has hom dimension \(k+1\). Their source contexts are the suspensions of the ordinary globular pasting diagrams obtained by composing a \(d\)-globe and a \((k+1)\)-globe along a \(k\)-face, in the displayed order. These contexts have one outer hom factor. Their total cells are therefore the ordinary strict hom composites.

Their raw head types are fixed recursively, not merely specified up to semantic equality. For \(d=k+1\), use one common head label \(V_d\) for both notations, with literal source \(s(x)\) and target \(t(z)\) for traversal order \(x,z\). For \(d>k+1\), set
\[
R_{d,k}(x,z):R_{d-1,k}(s x,z)\longrightarrow R_{d-1,k}(t x,z),
\]
\[
L_{d,k}(z,x):L_{d-1,k}(z,s x)\longrightarrow L_{d-1,k}(z,t x).
\]
Here the displayed lower terms are included in the head definition over its source context. Their common raw types agree by the same recursion and by the identifications in that globular pasting context. Consequently substitutions whose displayed \(k\)-interfaces agree literally are well typed. These heads are accepted by the operation clause: the claimed endpoint tables are the two faces of the ordinary strict composite of the source pasting diagram. Induction on \(d\) proves this using the lower heads.

Also fix horizontal whiskering heads
\[
\ell_d(h,x)=h\otimes x,
\qquad r_d(x,h)=x\otimes h
\]
for a hom-zero cell \(h\) (a global 1-term) and a hom-\(d\) cell \(x\) in the adjacent outer interval. For \(d=0\), both notations use the **same** binary global 1-composition head \(C\). For \(d>0\), their literal endpoints are respectively
\[
\ell_{d-1}(h,sx),\ \ell_{d-1}(h,tx),
\qquad
r_{d-1}(sx,h),\ r_{d-1}(tx,h).
\]
Their source contexts have one \(d\)-globe and one point as hom factors. Hence these too are operation heads, by induction. The common choice \(\ell_0=r_0=C\) is needed for the literal equalities in the base case below.

### D.2. An interval on the left of an arbitrary globe

Fix a hom-one generator \(b:b^-\to b^+\), and a hom-\(d\) globe generator \(A\), in consecutive outer intervals. Their source context is
\[
\Delta_d=\Sigma G_1\vee\Sigma G_d.
\]
For \(0\leq j<d\), write \(A_j^-\) and \(A_j^+\) for the two raw \(j\)-faces of \(A\), and put \(A_d^-=A_d^+=A\).

We construct a fixed operation head \(J_d\) with hom dimension \(d+1\) and top chain \(b\otimes A\). The base is
\[
J_0(b,x)=r_1(b,x),
\]
whose literal endpoints are \(C(b^-,x)\) and \(C(b^+,x)\).

Assume \(J_j\) has been defined for \(j<d\). Put
\[
F^-(A)=\ell_d(b^-,A),\qquad F^+(A)=\ell_d(b^+,A),
\qquad c_j^\alpha=J_j(b,A_j^\alpha).
\]
Define intermediate terms by
\[
P_{d,0}(A)=F^-(A),
\qquad P_{d,j+1}(A)=R_{d,j}(P_{d,j}(A),c_j^+),
\tag{1}
\]
and
\[
Q_{d,0}(A)=F^+(A),
\qquad Q_{d,j+1}(A)=L_{d,j}(c_j^-,Q_{d,j}(A)),
\tag{2}
\]
for \(0\leq j<d\). Set
\[
S_d(A)=P_{d,d}(A),\qquad T_d(A)=Q_{d,d}(A).
\tag{3}
\]
For use at dimension zero, set \(S_0(x)=C(b^-,x)\) and \(T_0(x)=C(b^+,x)\).

#### Literal typing

The \(j\)-source and target of \(P_{d,j}(A)\), for \(j<d\), are respectively
\[
S_j(A_j^-),\qquad S_j(A_j^+).
\tag{4}
\]
The corresponding faces of \(Q_{d,j}(A)\) are
\[
T_j(A_j^-),\qquad T_j(A_j^+).
\tag{5}
\]
These are literal term equalities. They follow by applying the recursively fixed mixed-composition head types to (1) and (2). In particular, the \(j\)-target in (4) is the literal source of \(c_j^+\), and the \(j\)-target of \(c_j^-\) is the literal \(j\)-source in (5). Thus every composition in (1) and (2) is well typed, including the unequal-dimension whiskerings.

At the final step \(j=d-1\), both composites use the common vertical head \(V_d\). Consequently
\[
S_d(A),T_d(A):
S_{d-1}(A_{d-1}^-)
\longrightarrow
T_{d-1}(A_{d-1}^+).
\tag{6}
\]
This establishes parallelism with the same raw type. No associativity conversion or identity coherence is used.

The same induction proves the complete lower-face formulas. If \(r\geq j\), the \(r\)-faces of \(P_{d,j}(A)\) are \(P_{r,j}(A_r^\alpha)\), and those of \(Q_{d,j}(A)\) are \(Q_{r,j}(A_r^\alpha)\), whenever \(r<d\). If \(r<j\), their negative and positive \(r\)-faces are \(S_r(A_r^-)\) and \(T_r(A_r^+)\). These formulas enumerate every lower argument needed by the substitutions in (1) and (2).

#### Acceptance of the new head

The declared hom-\(d\) top chains of (3) are
\[
T_{S_d}=b^-\otimes A+b\otimes A_{d-1}^+,
\qquad
T_{T_d}=b^+\otimes A+b\otimes A_{d-1}^-.
\tag{7}
\]
Indeed every composition before the last is with a cell of smaller declared dimension, so it leaves the hom-\(d\) top chain unchanged. The last composition adds the top chain of \(c_{d-1}^\alpha\), as shown in (7).

The tensor differential is
\[
\partial(b\otimes A)
=(b^+-b^-)\otimes A-b\otimes(A_{d-1}^+-A_{d-1}^-).
\]
More precisely, the tensor-cell table has, for \(1\leq r\leq d\), rows
\[
(b\otimes A)_r^-
=b^-\otimes A_r^-+b\otimes A_{r-1}^+,
\]
\[
(b\otimes A)_r^+
=b^+\otimes A_r^++b\otimes A_{r-1}^-,
\tag{8}
\]
and row zero \(b^-\otimes A_0^-\), \(b^+\otimes A_0^+\). Equations (6)–(8), and induction on \(r\), show that the **entire** tables of \(S_d,T_d\) are the two faces of the total cell of \(\Delta_d\). Therefore the head
\[
J_d(b,A)=\operatorname{coh}_{\Delta_d,\,S_d(A)\to T_d(A)}[\mathrm{id}]
\tag{9}
\]
is accepted by the operation clause. Its top chain is \(b\otimes A\). The proof applies at every \(d\); all lower heads were themselves accepted by the operation clause.

### D.3. Polynomial size with every substitution record included

Let \(D\) be the largest hom dimension required. Use context-qualified term records, intern fixed head labels, and store every substitution as a list of references to terms. Store the raw type of each term as references to its immediate endpoints and their already stored common type.

The mixed-composition heads needed above have parameters \((d,k,\mathrm{side})\), \(0\leq k<d\leq D\), with a common label in the vertical case. There are \(O(D^2)\) such heads, each on a pasting context of \(O(D)\) variables. Its head endpoints use two lower mixed-composition applications. The horizontal-whiskering heads have \(O(D)\) labels and contexts of \(O(D)\) variables. Their recursive endpoint definitions therefore use polynomially many records and references; in particular \(O(D^4)\) is a conservative joint bound.

For one \(J_d\) head context, globularity leaves only two face arguments \(A_r^-\), \(A_r^+\) at every dimension \(r<d\). Memoize the expressions
\[
P_{r,j}(A_r^\alpha),\quad Q_{r,j}(A_r^\alpha),
\quad 0\leq j\leq r\leq d,\quad \alpha\in\{-,+\},
\]
and the calls \(J_r(b,A_r^\alpha)\) for \(r<d\). There are \(O(d^2)\) distinct intermediate term records. Their complete source-context substitutions each list \(O(d)\) variable images. The lower-face formulas following (6) supply those images by references to the same memoized records. Thus one head context requires \(O(d^3)\) records and references, with no unfolded substituted term.

Summing over \(d\leq D\) gives \(O(D^4)\) records and references for the cylinder head family and its context-qualified endpoint DAGs. Allowing type records, source-label encodings, and a direct administrative implementation gives the safe polynomial bound \(O(D^6)\). This is a bound on the actual finite DAG encoding, not a notation that treats an unexpanded recursive definition as one record.

The same memoization works when applying \(J_d\) to already constructed terms \(b,A\), provided their lower-face terms have been recorded. The new expressions are indexed by the same \((r,j,\alpha)\) triples. Their argument substitutions point to the already stored faces of \(b,A\) and to the new intermediate records. One application, including its complete face DAG, adds at most \(O(d^3)\) records and references under this construction. Summing this over a sequence of at most \(D\) tensor applications is again polynomial.

### D.4. An exponential-support family

Let \(P_2\) be the ordinary directed path of two edges, and take
\[
\Gamma_n=\bigvee_{i=1}^n\Sigma P_2.
\]
For each adjacent hom factor, form the ordinary composite \(b_i\) of its two generating hom-one cells. This is an operation-only global 2-term with top chain \(e_{i,0}+e_{i,1}\).

Starting at the last factor, put
\[
A_1=b_n,
\qquad
A_{r+1}=J_r(b_{n-r},A_r)
\quad(1\leq r<n).
\]
By (9), every head in this DAG is accepted by the operation clause. Its size, including all auxiliary head contexts, head endpoint DAGs, types, and substitution entries, is polynomial in \(n\). The top chain is
\[
T_{A_n}=
\prod_{i=1}^n(X_{i,e_{i,0}}+X_{i,e_{i,1}}).
\]
It has exactly \(2^n\) monomials, since the two choices in each factor are distinct. Thus polynomial-size accepted operation-only DAGs do not have a polynomial support bound when dimensions are unrestricted.

### D.5. Consequence for ordinary compressed-trace proposals

A word listing all top basis tuples of this family has \(2^n\) distinct length-\(n\) substrings: the tuples themselves. A binary straight-line string grammar with \(g\) production rules generates at most \(g(n-1)\) distinct length-\(n\) substrings that cross a production's concatenation cut, plus single-letter cases. Every length-\(n\) substring crosses a cut at its lowest generating production. Hence a flattened listing requires \(g=\Omega(2^n/n)\), regardless of the order in which the tuples are listed.

Treating an entire basis tuple as one alphabet symbol also requires listing exponentially many distinct terminal symbols. Therefore ordinary compressed-word algorithms for trace monoids cannot be applied by first enumerating the atoms into an ordinary polynomial-size SLP. A method using a richer product compression could still exist; no impossibility statement about such a method is made.

### D.6. Reproducible checks

The accompanying `verify_r3_operation_tensors.py` constructs actual context-qualified raw term records and complete substitution tuples. For every application it checks the raw type of every substituted context variable. Head types are instantiated by memoized syntactic substitution; no semantic equality is used to accept a substitution. For every generated universal head it separately checks the two complete endpoint tables against the faces of the total cell of its explicit globular pasting context.

With `verify_r2_contraction.py` in the same directory, run

```sh
python3 verify_r3_operation_tensors.py --output r3-operation-tensors-verification.json
```

The default run verifies 401 operation heads through hom-globe dimension 19, checks 405,491 substituted variable declarations and 17,703 raw head applications, and expands the complete tables of the path-tensor examples for one through six factors. All assertions pass. The universal family uses 23,365 term records and 258,220 substitution entries. The additional 20-factor instance uses 6,278 term records and 142,963 substitution entries; its top chain has 1,048,576 monomials by the proved product formula, and its table is not expanded. The JSON file records these counts and the growth of the universal family at every tested dimension.

These finite checks exercise the construction; the all-dimension acceptance and size bounds follow from the inductions above.

### Dependencies

The tensor-row identities and the interpretation of ordinary hom composites are the Steiner semantics stipulated in r3. The source contexts above are explicit suspensions and compositions of globes, hence globular pasting contexts. The operation acceptance and literal typing proofs are given above and do not appeal to a general term-synthesis theorem or to a semantic-to-syntactic coercion.

## Part E. A correlated family with exponential ordered ABP width


This note concerns the full fragment, where accepted identity coherences may be used. It does not assert a reduction from USE, or a polynomial synthesis theorem for complexes of unbounded chain width.

### E.1. A bounded-width strict-composition DAG

Let \(K\) have a finite strongly loop-free unital basis \(B\), dimension \(n\), and at most \(w\) basis elements in each degree. Given an explicit cell table \(x\), Steiner's decomposition algorithm constructs a strict omega-composition DAG with at most

\[
1+(n+1)|B|2^w
\]

distinct cell-table records. Each non-atomic record has at most \(w+1\) immediate arguments. For fixed \(w\), the construction takes polynomial time in the explicit table and complex sizes.

Here is the proof, including the reason memoization is sufficient. An atom \(\langle b\rangle\) is the table obtained by iterating the positive and negative parts of the differential of \(b\). Apply Steiner, Proposition 5.4, to a non-atomic table \(y\) of decomposition index \(r\). The resulting arguments \(y_i\) satisfy

\[
(y_i)_k^\alpha=y_k^\alpha\quad(k<r),\qquad
(y_i)_k^\alpha=\langle b_i\rangle_k^\alpha\quad(k>r).
\]

Their degree-\(r\) source chains are successive frontiers

\[
F_i=y_r^-+\sum_{j<i}
\bigl(\langle b_j\rangle_r^+-\langle b_j\rangle_r^-\bigr),
\]

and their degree-\(r\) targets are \(F_{i+1}\). All chains are nonnegative and have coefficients zero or one. Every argument has strictly smaller decomposition index than \(r\).

Consequently, relative to the *original input table* \(x\), every non-root table generated recursively has this form for some cut \(r\), atom \(b\), and degree-\(r\) chain \(F\):

\[
y_k^\alpha=x_k^\alpha\ (k<r),\qquad
(y_r^-,y_r^+)=(F,F+\langle b\rangle_r^+-\langle b\rangle_r^-),\qquad
y_k^\alpha=\langle b\rangle_k^\alpha\ (k>r).
\tag{1}
\]

Indeed the next cut is smaller than the preceding cut. The algorithm preserves the already unchanged prefix below the new cut and replaces every row above that cut by a single atom table. There are at most \(n+1\) cuts, \(|B|\) choices of \(b\), and \(2^w\) choices of \(F\). This proves the record bound.

The atom list at a decomposition step consists of at most one atom of dimension greater than \(r+1\), and atoms of dimension \(r+1\) selected from a 0/1 residual chain. Its length is at most \(w+1\). Its required order can be found by topologically sorting the precedence relation

\[
\langle a\rangle_r^+\cap\langle b\rangle_r^-\ne\varnothing
\quad\Longrightarrow\quad a\text{ precedes }b.
\]

Loop-freeness makes this relation acyclic. Computing all atom tables, hashing tables, sorting these finite lists, and updating frontiers use polynomially many integer operations per distinct record. Coefficients in every resulting cell table are zero or one.

This is a DAG-size bound. The unfolded composition tree can have exponentially many leaves. The exact executable `explore_r3_decomposition.py` implements the stated decomposition and checks every resulting table and interface.

The decomposition formulas are from Steiner, *Omega-categories and chain complexes*, Propositions 5.1, 5.2 and 5.4, and Theorem 5.6: <https://arxiv.org/pdf/math/0403237>. The bounded-width memoization bound above is a direct additional deduction from those formulas.

### E.2. Support and accepted identity transports

For a cell in the ordinary strict category on a globular pasting context, define its generator support to be the union of the basis elements in its table rows, closed under the source and target dependencies of the original globular generators. This concerns original context generators, not Cartesian products of tensor basis elements.

**Support under composition.** If \(z=u\mathbin{\#_r}v\), then

\[
\operatorname{supp}(z)=\operatorname{supp}(u)\cup\operatorname{supp}(v).
\tag{2}
\]

Rows above \(r\) add, and rows below \(r\) agree. The only row omitted from the composite is the common degree-\(r\) interface \(u_r^+=v_r^-\). A basis element of this interface either belongs to the retained source \(u_r^-\), or has nonzero coefficient in
\(\partial u_{r+1}=u_r^+-u_r^-\), and hence belongs to the dependency closure of a retained higher-dimensional basis element. This proves that no generator disappears. The converse inclusion follows from the composition formula.

It follows from atomic generation and (2) that for a strict functor determined by generator images, the support of a cell's image is the union of the supports of the images of the generators in that cell's support.

**Syntactic support.** For an accepted term \(t:A\), its free-variable set \(\operatorname{Var}(t:A)\) equals the generator support of its strict-collapse image. Prove this by induction on the accepted term DAG. A variable gives its globular dependency closure. The strict collapse of an operation's total cell uses all generators of its head context. An identity coherence uses all head-context generators by its full-support premise and the induction hypothesis on its endpoints. Substitution then uses the preceding functor-support rule. Thus accepted heads do not introduce free variables that disappear from the entire collapsed cell table.

The support of a strict cell on a globular pasting context is itself a globular pasting subcontext. One can prove this by induction on context dimension using the strict hom decomposition: a cell spanning an outer interval is a tuple of cells in the ordinary adjacent hom categories. Its support is the wedge of the suspensions of their support pasting subcontexts. The base case is one vertex. In the present three-factor application, the adjacent hom supports are simply contiguous path segments and a globe or one of its iterated faces.

Consequently two parallel raw terms with equal denotations can be restricted to their common support pasting subcontext. Their endpoints then have full variable support there, and the identity coherence on those endpoints is accepted. The inclusion of that subcontext in the ambient context is injective on the relevant tensor bases, so semantic equality in the ambient category is also equality in the restricted head context.

### E.3. Aligning a strict composition interface

Suppose already constructed terms \(p,q\) have semantically matching \(j\)-dimensional interfaces, where \(j\ge1\) is a global composition dimension. Put \(a=\partial_j^+p\). We construct \(q'\) with the same denotation as \(q\) and literal negative \(j\)-face \(a\).

Start with \(q'=q\). Its two global zero-dimensional endpoints agree literally with those of \(a\), since semantic equality of generating objects is literal equality. For \(h=1,\ldots,j-1\), lower-dimensional interfaces have already been aligned. Therefore the following pairs of terms have equal literal types as well as equal denotations:

\[
\partial_h^-a,\ \partial_h^-q',
\qquad
\partial_h^+q',\ \partial_h^+a.
\]

Make their accepted identity coherences \(\eta_h^-\) and \(\eta_h^+\) on their support pasting subcontexts. Replace

\[
q'\longleftarrow\eta_h^-\mathbin{\#_h}q'\mathbin{\#_h}\eta_h^+.
\]

These are mixed-dimensional ordinary composition heads, and their literal interfaces match by construction. This aligns both \(h\)-faces without changing any previously aligned lower face or the denotation of \(q'\).

Finally make the identity coherence
\(\eta:a\Rightarrow\partial_j^-q'\), whose endpoints now have the same literal type, and replace \(q'\) by \(\eta\mathbin{\#_j}q'\). The composite \(p\mathbin{\#_j}q'\) is now literally well typed and denotes the required strict composite.

At most \(2j-1\) identity coherences and \(2j-1\) mixed compositions are used for one interface. A strict composition in a Gray hom has global composition dimension at least one, so every composition head in this procedure is an ordinary one-adjacent-hom pasting operation. No horizontal composite of two positive-dimensional hom cells is being treated as an ordinary operation.

Term DAG references allow reuse of the existing endpoint terms in the new coherence heads. Alternatively, a syntax encoding with separately renamed head contexts can memoize restriction of a term to a support subcontext. Index each renamed copy by the pair consisting of its original ambient term record and its destination support context. All calls that construct new identity heads and repair interfaces remain in the original ambient context; renaming does not recursively invoke the repair procedure. For the present three-factor complex there are only polynomially many destination contexts: each path has finitely many contiguous segments and the globe has \(2D+1\) faces including itself. Each original record is therefore copied at most polynomially many times. Instantiating an identity head back along the inclusion reuses its original endpoint records. Hence restriction and every complete substitution tuple have polynomial total cost.

### E.4. Application to the correlated template

Let \(A=C\) be the two-edge path, \(G_D\) a globe with \(D\ge0\) even, and

\[
K=A\otimes G_D\otimes C,\qquad N=D+2.
\]

There are \(25(2D+1)\) tensor basis elements. Every chain degree has at most

\[
2(3\cdot3+2\cdot3+3\cdot2+2\cdot2)=50
\]

basis elements. Thus Section 1 applies with the constant width bound \(w=50\).

Let \(g\) denote the top globe generator and put

\[
I=a_1\otimes g\otimes c_2,\qquad
S=a_1\otimes g\otimes c_1+a_2\otimes g\otimes c_2,\qquad
B=\tau_{N-1}^-+\partial I.
\]

Use the table of \(\tau\) below degree \(N-1\), the rows \((B,B+\partial S)\) in degree \(N-1\), and the top rows \((S,S)\).

Here is the positivity check. Write \(\partial a_i=u_i-u_{i-1}\) and \(\partial c_j=v_j-v_{j-1}\). If \(D>0\) is even, write \(\partial g=g^+-g^-\). For the four top basis elements \(q_{ij}=a_i\otimes g\otimes c_j\), the tensor differential is

\[
\begin{aligned}
\partial q_{ij}
={}&(u_i-u_{i-1})\otimes g\otimes c_j\\
&-a_i\otimes(g^+-g^-)\otimes c_j\\
&-a_i\otimes g\otimes(v_j-v_{j-1}).
\end{aligned}
\tag{4}
\]

Thus the first path coordinate advances from index 1 to index 2, and the last path coordinate advances from index 2 to index 1. Their top-dimensional precedence order is

\[
q_{12}\prec q_{11}\prec q_{21},\qquad
q_{12}\prec q_{22}\prec q_{21}.
\]

The two top sets \(E_0=\{q_{12}\}\) and \(E_1=\{q_{12},q_{11},q_{22}\}\) are downsets. For either downset \(E\), consider \(F_E=\tau_{N-1}^-+\partial[E]\). On an interior path facet its coefficient is the indicator that the preceding top element belongs to \(E\), minus the indicator that the succeeding top element belongs to \(E\). Downward closure makes this coefficient zero or one. On an incoming exterior path facet it is one minus the succeeding-element indicator; on an outgoing exterior path facet it is the preceding-element indicator. The middle-globe facets in (4) are exterior: the coefficient at \(a_i\otimes g^+\otimes c_j\) is \(1-1_{q_{ij}\in E}\), and the coefficient at \(a_i\otimes g^-\otimes c_j\) is \(1_{q_{ij}\in E}\). These exhaust the degree-\(N-1\) basis elements incident with a top element, and every displayed coefficient belongs to \(\{0,1\}\).

When \(D=0\), the middle generator is a vertex and the middle line of (4) is absent. The two path-coordinate signs, the same four-element precedence order, and all remaining facet calculations are unchanged. Thus both \(B=F_{E_0}\) and \(B+\partial S=F_{E_1}\) are nonnegative 0/1 chains for every even \(D\ge0\). The boundary equations follow from \(\partial^2=0\); the lower rows and augmentation are those of \(\tau\). All rows together require \(O(D+1)\) entries because the degree width is at most 50.

Every tensor atom in this fixed three-factor complex has a polynomial-size accepted operation-only term. A path-factor basis element has degree zero or one. Degree-zero factors use ordinary 1-cell whiskering; a degree-one factor uses the left- or right-interval tensor constructor. The arbitrary-dimension left constructor is proved and checked in `r3-operation-tensors.md`; the right constructor follows by the naturality-square induction described below. At most two interval constructors are needed per atom, so the atom library is polynomial in \(D\).

Apply the bounded-width decomposition, then translate each composition by Section 3. The result is a polynomial-size accepted term DAG with top chain exactly \(S\). Identity coherences can occur in the translation, so this conclusion concerns the full fragment.

### E.5. Right-interval tensor constructor

Write \(J_d(a,b)\) for a cell with top chain \(a\otimes b\), with \(a\) of hom degree \(d\) and \(b:b^-\Rightarrow b^+\) of hom degree one. Let its source and target terms be \(U_d(a,b),V_d(a,b)\).

For \(d=0\), \(J_0(a,b)\) is ordinary left whiskering of \(b\) by the 1-cell \(a\), and

\[
U_0(a,b)=C(a,b^-),\qquad V_0(a,b)=C(a,b^+).
\]

Inductively, the endpoint contexts \(U_{d-1}(z,b),V_{d-1}(z,b)\) use their top-dimensional input \(z\) exactly once, through an ordinary whisker followed by mixed ordinary compositions at positive global composition dimensions. They therefore have literal functorial lifts along \(a:a^-\Rightarrow a^+\). At the unique input replace \(z\) by \(a\); at each composition node retain its constant argument and use the corresponding mixed-dimensional composition head. Denote the resulting lifts by \(U_{d-1}^{\uparrow}(a,b)\) and \(V_{d-1}^{\uparrow}(a,b)\).

In the next display, \(\#_d\) means composition at **global** dimension \(d\), equivalently at hom dimension \(d-1\). Set

\[
\begin{aligned}
U_d(a,b)&=J_{d-1}(a^-,b)\mathbin{\#_d}V_{d-1}^{\uparrow}(a,b),\\
V_d(a,b)&=U_{d-1}^{\uparrow}(a,b)\mathbin{\#_d}J_{d-1}(a^+,b).
\end{aligned}
\]

The interfaces are literally \(V_{d-1}(a^-,b)\) in the first composite and \(U_{d-1}(a^+,b)\) in the second. Both composite endpoints are therefore parallel without a type conversion.

The unique top-input whisker in \(U_{d-1}\) is at \(b^+\) when \(d\) is even and at \(b^-\) when \(d\) is odd; the corresponding whisker in \(V_{d-1}\) is complementary. Thus the top chains of the two displayed terms are

\[
a^-\otimes b+a\otimes b^{(-1)^d-},
\qquad
a^+\otimes b+a\otimes b^{(-1)^d+},
\]

which are precisely the two top boundary rows of the tensor cell \(a\otimes b\). The lower rows follow from the lifted endpoints and the induction hypothesis. Hence the head on context \(\Sigma G_d\vee\Sigma G_1\) with these endpoints is accepted by the operation clause. Each endpoint context adds one composition node at each recursive level; memoizing all dimension and lifting-height parameters gives polynomially many records.

### E.6. An accepted family with exponential ordered ABP width

Begin with a 1-cell variable \(z\), of hom degree zero. At step \(r\ge1\), substitute the preceding term \(R_{r-1}\), of hom degree \(2r-2\), for the top globe generator in the even-dimensional template \(D=2r-2\). Substitute its literal iterated source and target terms for the corresponding lower globe variables. Put a fresh two-edge path on each side. The substitution is literally well typed because these are the actual boundaries of \(R_{r-1}\).

The resulting accepted term \(R_r\) has top polynomial

\[
P_0=z,\qquad
P_r=a_{r,0}P_{r-1}c_{r,0}+a_{r,1}P_{r-1}c_{r,1}.
\tag{3}
\]

All template dimensions are even, so Section 4 applies at every step. There are polynomially many template records and substitution entries in \(r\); the preceding term and its literal boundaries are referenced, not unfolded separately for each monomial. The ambient context has \(2r\) two-edge path factors and one point factor. The output has global dimension \(2r+1\).

There are exactly \(2^r\) top monomials. Flatten their coefficient tensor at the cut immediately before the central variable \(z\). Every left-edge word has one matching reversed right-edge word, and two distinct left-edge words have distinct right-edge words. Thus the flattening matrix is a \(2^r\)-by-\(2^r\) permutation matrix and has rank \(2^r\) over every field.

For an arithmetic branching program reading the factor blocks in their fixed order, cutting at that position expresses its polynomial as a sum of one prefix polynomial times one suffix polynomial per cut vertex. Its flattening rank is therefore at most its width at that cut. Consequently every such branching program for \(P_r\) has width at least \(2^r\).

This is a lower bound for ordered branching programs, not for all structured circuits. The recurrence (3) itself has a nested interval parse tree of polynomial size.

### E.7. Executable checks

`verify_r3_correlated_terms.py` constructs actual raw term DAGs, rather than assigning a table directly to an unverified term label. It checks every substitution against literal raw types, verifies every operation head against its full total-cell table, restricts each identity head to an explicitly reconstructed support pasting context, verifies full variable support and semantic equality there, and compares the final full table with the template in Section 4.

Run:

```sh
python3 verify_r3_correlated_terms.py --max-d 8 --palindrome-levels 3 --output r3-correlated-terms-verification.json
```

The fixed templates have been checked for \(D=0,2,4,6,8\). At \(D=8\), the implementation produced 1,377 distinct decomposition tables, 230,030 raw term records, and 685 accepted heads; it checked 3,218,559 literal variable assignments. The heads comprise 135 operation heads and 550 full-support identity heads. The implementation's additional palindrome check instantiates the actual templates by their literal globe boundaries and verifies the resulting monomials and the permutation-matrix flattening.

The general conclusions above follow from the proofs, not from extrapolating these finite checks.

### Scope

The conclusion supplies the particular correlated wrapper, and hence can be used to build further accepted term families by substitution. It does not establish that arbitrary ordered 0/1 circuits have polynomial-size accepted term DAGs. The bounded-width theorem applies to the explicit fixed three-factor template before substitution; an arbitrary many-factor tensor complex has unbounded width and can have exponentially many basis elements.

## Part F. The structured-circuit decision case


Theorem 4.20 of Berkholz, Micun and Razgon, *Proof Systems Based on
Structured Circuits*, arXiv:2605.12378v3, dated 10 December 2026, gives a
deterministic polynomial-time equality test, with a separating assignment
on unequal inputs, for two d-SDNNFs respecting possibly different vtrees:

<https://arxiv.org/html/2605.12378v3>

Here a vtree is a binary tree whose leaves are the variable blocks. A
structured decomposable circuit requires each product to follow a cut
specified by that tree. Determinism requires the supports at alternative
sum inputs to be disjoint. Having interval labels alone does not impose
one such tree on an entire circuit.

### Conditional consequence for EQ

Suppose an algorithm takes an accepted term DAG and produces, in
polynomial time, an equivalent polynomial-size structured circuit for
its top chain, together with a vtree witnessing the structure. The
vtree may depend on the term and may differ for the two terms being
compared. Then EQ is in deterministic polynomial time.

To prove this implication, encode each factor-basis choice by a block of
Boolean bits. Replace the indicator for a basis element by the
conjunction describing its bit code. Distinct codes in a block are
disjoint. Products join disjoint blocks, and 0/1 coefficients ensure
that sums are deterministic. Refine the block vtree by a fixed tree
on each block's bits. The result is a d-SDNNF of polynomial size.
Unused bit codes are rejected. Equality of the two d-SDNNFs is exactly
equality of the top-chain supports, so Theorem 4.20 applies.

This implication also gives a direct deterministic case when the
already compiled row circuits themselves have supplied vtrees. It
does not require the two vtrees to agree.

### A checkable sufficient condition on interval circuits

There is a simple restricted case in which the required structure can
be read from the supplied circuit. Remove zero and unit gates, and
contract sums and products with only one remaining input. If the
nonempty gate intervals are laminar—any two are disjoint or one is
included in the other—then their inclusion tree can be refined to a
binary vtree respecting every product.

For a product with two nonempty consecutive child intervals, those
children partition its parent interval. Any further gate interval
crossing that partition would overlap a child without inclusion, in
conflict with laminarity. Hence the required partition is compatible
with every other required partition. Insert binary nodes where a
partition has more than two children. Each sum stays at its unchanged
interval. This constructs the vtree in polynomial time.

Laminarity is sufficient, not necessary: a circuit that fails this
test might have another small equivalent structured circuit.

### Why this is not yet the requested algorithm

No polynomial structured-circuit compilation theorem for all accepted
Gray terms has been proved here. The operation-only tensor family and
the correlated palindrome family do not disprove such a theorem:
both have polynomial-size structured circuits, even though the first
has exponentially many monomials and the second has exponential width
for an ordered arithmetic branching program.

The support and transport theorem also means that a proof based only
on one fixed literal boundary bracketing would be insufficient in the
full fragment. Accepted identity coherences can align semantically
equal interfaces while preserving the top chain. A successful
compilation theorem must survive those transports.

The remaining requirement is an actual construction of the small
structured circuit (or another deterministic equality algorithm),
not merely a choice of which published equality algorithm to invoke.
The recent theorem removes the need for the two outputs to use the
same vtree; it does not supply the missing small circuits.

## Verification supplied with this report

All programs use Python 3.10 or later and the standard library. The
evidence archive supplies their local dependencies and the exact JSON
outputs. The checks have distinct scopes:

| Program | Completed verification |
|---|---|
| `verify_r3_structural.py` | 4,820 subchains; 7,810 integer affine-coordinate vectors; 552 three-state matrix-filter comparisons on 276 explicit languages |
| `verify_r3_operation_tensors.py` | 401 operation heads checked against complete tables; 405,491 literal substitution checks; full path-tensor tables through six factors |
| `verify_r3_correlated_terms.py` | Correlated templates at D = 0, 2, 4, 6, 8, including actual support restriction and full-variable identity heads; at D = 8, 3,218,559 literal substitution checks and 685 accepted heads |
| Palindrome construction in the preceding program | Three wrapper levels, seven ambient factors, eight exact top monomials, and flattening rank eight; substitutions use the actual literal globe boundaries |

The operation-only checker also constructs a twenty-factor term with
6,278 new raw term records and
142,963 new substitution entries, after
constructing the reusable head family. Its full million-monomial table
is not expanded: the count \(2^{20}\) follows from the general tensor
formula proved in Part D. All its raw substitutions are checked.

The checkers distinguish term records, head records, and substitution
entries; none of those counts is silently substituted for the entire
input size. The programs do not implement unrestricted EQ, and their
finite runs are not used as substitutes for the arbitrary-dimension
proofs. The asymptotic complement lower bound is an external theorem,
not an assertion established by small examples.

From the extracted archive directory, the main reproducibility commands
are:

```sh
python3 verify_r3_structural.py --output r3-structural-verification.json
python3 verify_r3_operation_tensors.py --max-template-dimension 19 --expanded-factors 6 --large-factors 20 --output r3-operation-tensors-verification.json
python3 verify_r3_correlated_terms.py --max-d 8 --palindrome-levels 3 --output r3-correlated-terms-verification.json
```

`explore_r3_decomposition.py --max-d 10` separately reports memoized
strict-composition sizes and their much larger unfolded leaf counts.
Its results concern semantic decompositions; the correlated-term checker
performs the additional raw-syntax and acceptance checks.

## Final status of the requested decision problem

The universal paired-grid realization proposed in the note is now
excluded by an output-size lower bound. This remains true with a
pair-dependent common 0/1 baseline and for a frontier supplied as a
boundary row of a higher accepted term. The particular hard input
languages have right-linear grammars. Their chosen frontier cells are
expensive to express even though equality of the input languages is
among the known deterministic cases. This is why the new size lower
bound cannot itself establish a decision-complexity separation.

The full-variable condition permits known equal interfaces to be
transported to the same literal type with polynomial overhead. The
operation-only fragment permits polynomial DAGs with exponentially many
monomials. The full fragment permits polynomial DAGs whose top
polynomials have exponential ordered ABP width. Thus neither explicit
top-row enumeration nor a general polynomial conversion to an ordered
ABP supplies the missing algorithm.

The following precise obligations remain:

1. **Q1, reduction direction:** construct a polynomial-time map from
   arbitrary USE instances to parallel accepted term DAGs, avoiding the
   excluded frontier and monotone-encoding classes, and prove acceptance
   for every output head.
2. **Q1, algorithm direction:** prove a deterministic polynomial-time
   equality algorithm for all accepted terms. One sufficient route is a
   polynomial compilation to structured circuits, with independently
   chosen vtrees, but that compilation has not been constructed.
3. **Q2:** prove one of those decision alternatives for all operation-only
   terms. The all-dimension cylinder family is an expressibility result,
   not such a decision theorem.
4. **Q3:** characterize the polynomial-size image class strongly enough
   to obtain a conclusion in items 1 or 2. The explicit lower bounds,
   transport theorem, and accepted examples in this report constrain
   that class without characterizing it.

No unrestricted reduction or deterministic polynomial-time algorithm
is claimed. The attached note's main completion criterion remains unmet.

## Primary references

- R. Steiner, *Omega-categories and chain complexes*, Homology, Homotopy
  and Applications 6 (2004). Proposition 5.4 supplies the decomposition
  used in Part E; Theorem 6.2(iii) supplies the 0/1-row property used
  throughout. <https://arxiv.org/pdf/math/0403237>.
- E. Finster and S. Mimram, *A Type-Theoretical Definition of Weak
  omega-Categories*. Source for the raw CaTT variable and substitution
  convention. <https://arxiv.org/pdf/1706.02866>.
- G. Van den Broeck, *Deterministic DNNF Is Not Polynomially Closed
  Under Negation*, current author preprint, Corollary 37. Accessed
  14 December 2026.
  <https://ucla-starai.github.io/ddnnf-negation/negation-of-ddnnf.pdf>.
- C. Berkholz, M. Micun and I. Razgon, *Proof Systems Based on
  Structured Circuits*, arXiv:2605.12378v3, 10 December 2026,
  Theorem 4.20. <https://arxiv.org/html/2605.12378v3>.

The supplied r3 note is reproduced in the evidence archive. Its stated
row compiler and EQ ≤ USE reduction are used as premises here.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: verified (partial answer; Q1–Q3 unresolved).** Evidence `tools/researcher-checks/gray-side-condition-shared-cost-r3-evidence.zip`; all five programs re-run here, exit 0 (structural checks, operation tensors to template dimension 19, correlated terms at D = 8 with 3,218,559 assignments).

1. **The paired-grid route to USE ≤ EQ is closed.** Using Van den Broeck's lower bound for complements of unambiguous right-linear languages (Corollary 37: grammar size m^{Ω(log m)}), accepted terms realizing the paired-grid frontiers F_P need superpolynomial size, also with a pair-dependent 0/1 baseline. Transfer argument (Part A) read; correct. Fixed-ambient monotone encodings cannot reflect equality (B.2).
2. **Equality with a supplied filler is easy (Proposition 4, B.4).** If an accepted term v from t to u is supplied, ⟦t⟧ = ⟦u⟧ iff v's top chain is 0 (positivity), decidable in linear time on the circuit. Correct; this is a usable certificate form for the checker.
3. **Expressiveness.** Full-support coherences can transport known equal interfaces with polynomial overhead (Part C); operation-only terms of polynomial size have 2ⁿ top monomials (Part D); full-fragment terms exceed polynomial ordered-ABP width (Part E). Equality for supplied structured circuits is deterministic polynomial (Part F).

**Consequences.** E9: the deterministic complexity of the coherence-equality test stays open and is tied to deterministic slice equality for unambiguous grammars, itself open in the literature; the obvious reductions are now excluded and the obvious algorithms (top-row enumeration, ordered-ABP conversion) fail. The checker keeps the exact symbolic test, with random evaluation as a pre-filter and, newly, supplied fillers as polynomial-time equality certificates. Under the 2026-11-20 rule no further prompt: a positive answer would only improve a worst-case bound that already has a working implementation, and the line is advancing one construction at a time (rule 11). Closed with remainder.
