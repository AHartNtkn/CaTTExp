# Gray-shaped CaTT: disproof of Q1 and auxiliary coherence results

## Result and scope

**Q1 is false as written.** No translation can satisfy its clause 4. The least counterexample is the pasting context

\[
D^1=(x:\star,\ y:\star,\ f:x\to y),
\]

with compared terms \(x,y\), of ambient dimension 0. The connecting-cell dimension is 1. The same obstruction has a suspension in every dimension.

This is a complete negative answer to the main question under the attachment's §4 criterion, which expressly accepts a disproof of Q1. It is a failure of the stated faithfulness condition. It does not disprove an equivalence formulated with **invertible CaTT connectors on both sides**.

The separate general assertion in Q2 and the full alternatives in Q3 are not settled here. The additional results proved below are:

1. Q2 in ambient dimensions 0 and 1, allowing all inverse-destructor expressions of those dimensions.
2. An exact characterization of the displayed `inv` judgment in ambient dimensions at least 2.
3. Coherence for inverse-free terms with equal Gray images, in every dimension, using the attachment's stipulated fullness of L.
4. The resulting inverse-free Q2 statement when there is at most one positive-dimensional suspension summand.

All rules and quantifiers are read as stated in the attachment. In particular, no computation equations are added to L⁺. The conclusions that use its stated semantic interpretation or fullness are identified below.

### Dimension convention

A term of type \(\star\) has **ambient dimension 0**. A term between ambient \(d\)-terms has ambient dimension \(d+1\). An ambient \((d+1)\)-cell between fixed 0-cells has **hom-dimension \(d\)**. Thus Q3's hom-dimension bound 2 reaches ambient dimension 3; the ambient-dimension-1 theorem below does not reach that bound.

Composition \(u;v\) is read from left to right, as in the attachment's destructor types.

## 1. A relation-theoretic obstruction to clause 4

For a fixed context and type, write

\[
s\mathrel{R_C}t
\quad\Longleftrightarrow\quad
\text{there is a CaTT term }s\to t,
\]

and

\[
u\mathrel{R_I}v
\quad\Longleftrightarrow\quad
\text{there is an L⁺ term }h:u\to v
\text{ with a derivation of }h\ \mathrm{inv}.
\]

### Lemma 1.1

The relation \(R_I\) is symmetric.

**Proof.** Given \(h:u\to v\) with \(h\ \mathrm{inv}\), DES supplies

\[
h^{-\ell}:v\to u,
\qquad h^{-\ell}\ \mathrm{inv}.
\]

No cancellation equation, composition closure, or higher coherence is needed. ∎

### Lemma 1.2

For any function \(F\), the relation

\[
s\mathrel{R}t\quad\Longleftrightarrow\quad F(s)\mathrel{R_I}F(t)
\]

is symmetric.

**Proof.** Reverse the right-hand relation using Lemma 1.1, then use the displayed equivalence for the ordered pair \((t,s)\). Injectivity of \(F\) is unnecessary. ∎

Clause 4 says precisely that \(R_C\) is such a relation, with \(F=\operatorname{tr}\). It therefore requires directed CaTT reachability to be symmetric in every context.

## 2. The least counterexample

In \(D^1\), the variable rule gives

\[
D^1\vdash f:x\to y.
\]

There is no CaTT term of type \(y\to x\). Here is a direct justification from the stated syntax.

### Lemma 2.1: one-dimensional terms give directed paths

Every ambient 1-dimensional CaTT term over a globular context denotes a directed path in that context's generating 1-graph.

**Proof by structural induction.**

- A 1-variable denotes its generating edge.
- A 1-dimensional coherence-case constructor has 0-dimensional endpoint terms. Those endpoint terms are variables. Full support therefore forces its pasting arity to consist of one 0-variable, and both endpoints are that variable. It denotes the empty path.
- A 1-dimensional operation-case constructor has a 1-dimensional chain as its pasting arity. Indeed, an arity of dimension at least 2 would have a boundary with positive-dimensional variables, which cannot equal the support of a 0-dimensional endpoint term. Its substitution assigns directed paths to the successive generating edges, by induction. The term denotes their concatenation.

These are all term constructors in CaTT. Substitution preserves the stated path sources and targets by its typing rules. ∎

The paths in the 1-graph of \(D^1\) are exactly:

| Source | Target | Directed paths |
|---|---|---|
| \(x\) | \(x\) | empty path \(1_x\) |
| \(x\) | \(y\) | \(f\) |
| \(y\) | \(x\) | none |
| \(y\) | \(y\) | empty path \(1_y\) |

Hence \(xR_Cy\), but not \(yR_Cx\).

### Theorem 2.2: Q1 has no solution

There is no translation satisfying clauses 1–4 of Q1.

**Proof.** Suppose such a translation exists. Clause 4 applied to \(f:x\to y\) gives an `inv` term

\[
h:\operatorname{tr}(x)\to\operatorname{tr}(y).
\]

DES gives an `inv` term

\[
h^{-\ell}:\operatorname{tr}(y)\to\operatorname{tr}(x).
\]

Clause 4 applied to the ordered pair \((y,x)\) now gives a CaTT term \(y\to x\), contradicting Lemma 2.1. ∎

The proof does not assume that the translation fixes variables, preserves their distinctness, or commutes strictly with substitution. Clause 4 alone is impossible.

### Minimality

The compared-term dimension 0 is the least nonnegative dimension. A 0-dimensional pasting context is \(D^0=(x:\star)\); it has just one 0-term, so it cannot exhibit asymmetric reachability between two 0-terms. The next disk, \(D^1\), does exhibit it. Thus the stated context dimension and compared-term dimension are minimal.

## 3. A counterexample in every dimension

For each \(d\geq0\), let \(D^{d+1}\) be the globular pasting disk with parallel generating boundary \(d\)-cells \(s_d,t_d\) and generating top cell

\[
a_{d+1}:s_d\to t_d.
\]

CaTT derives this forward arrow by the variable rule. It cannot derive a reverse arrow: interpret the context in the strict disk, obtained by suspending the walking-arrow category \(d\) times and adjoining identity cells above its dimension. Its relevant iterated hom is the walking-arrow category, so the reverse hom is empty. Strict categories supply the corresponding CaTT interpretation by evaluating compositions strictly and coherence-case terms as identities; this is compatible with the CaTT semantics in [1].

Applying the argument of Theorem 2.2 to \((s_d,t_d)\) gives a contradiction in each dimension \(d\). In particular, raising the lower dimension bound in Q1 cannot repair clause 4.

## 4. What goes wrong with the parenthetical in Q1

The statement that a CaTT term joining two terms is “hence an invertible one” is false. A generating variable, such as \(f:x\to y\), is already a counterexample.

The relevant distinction is between the two inference rules for the common `coh` syntax. The **coherence-case rule** produces invertible cells; the **operation-case rule** also supplies composites of noninvertible generators. Benjamin–Finster–Mimram distinguish these rules explicitly in §4.2 [1]. Benjamin–Markakis's invertibility theorem likewise has a dimension hypothesis for coherence cells, and its finite-computad criterion does not mark generating cells invertible [2, Propositions 16 and 37].

A possible revised clause is

\[
\begin{aligned}
&\text{there exists an invertible CaTT term }t\to t'
\\[-2pt]
&\hspace{2em}\Longleftrightarrow
\text{there exists an `inv` L⁺ term }
\operatorname{tr}(t)\to\operatorname{tr}(t').
\end{aligned}
\]

This removes the asymmetry obstruction. It changes the mathematical assertion, and no proof or disproof of the resulting all-context equivalence is asserted here.

## 5. What this establishes about Q2 and its proposed implication

Let \(|t|\) denote the cartesian strict image of an L⁺ term over a pasting context \(\Gamma\), in

\[
C_\Gamma=\nu(\lambda\Gamma).
\]

Q2 asks about parallel terms satisfying \(|t|=|t'|\). The counterexample in §2 does not satisfy that hypothesis: \(|x|\neq|y|\). Therefore it is not a counterexample to Q2.

Proving an equal-image theorem would not remove the contradiction in clause 4. That clause compares arbitrary directed CaTT connectors with invertible target connectors, including the noninvertible generator \(f\). A successful reduction to Q2 would first need a different faithfulness statement.

There is a logical qualification: since the general truth of Q2 is not established here, this report does not claim to disprove the material implication \(\mathrm{Q2}\Rightarrow\mathrm{Q1}\). Theorem 2.2 instead gives

\[
(\mathrm{Q2}\Rightarrow\mathrm{Q1})\Rightarrow\neg\mathrm{Q2}.
\]

Thus Q2 and the stated Q1 cannot both be true.

## 6. The marking judgment and strict identities

This section uses the attachment's Steiner description and its convention that the top tensor \(\tau_\Delta\) has ambient dimension

\[
1+\sum_i\dim\Theta_i
\quad\text{for}\quad
\Delta=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_n.
\]

“Positive-dimensional factor” is read in the hom dimension used to define mixed tensors.

### 6.1 Positive chains

For a \(d\)-cell \(z\) in \(\nu K\), write \(c_d(z)\in K_d^+\) for its degree-\(d\) chain. Steiner's double-sequence construction gives

\[
z\text{ is an identity }d\text{-cell}\iff c_d(z)=0,
\qquad
c_d(z\mathbin{\#_j}w)=c_d(z)+c_d(w)\quad(j<d).
\]

These follow from the composition formula in Definition 2.6, Proposition 2.7, and the positivity condition in Definition 2.8 of [3]. For a pasting diagram, the positive monoid of \(\lambda\Gamma\) is free on its generating cells, so a finite sum of positive chains is zero only when every summand is zero.

### Proposition 6.2

Every term marked `inv` has an identity cartesian strict image, in each positive ambient dimension.

**Proof by induction on the marking rules.** An uninstantiated coherence-case constructor denotes an identity in \(\mathfrak F(\Delta)\). Its cartesian image remains an identity under the strict substitution functor \(C_\Delta\to C_\Gamma\); an instantiated L⁺ term need not itself admit an interpretation in the unlocalized \(\mathfrak F(\Gamma)\). A mixed top tensor collapses to an identity under \(\pi_G\). For a nonmixed marked operation, its positive-dimensional top factors are substituted by marked terms; induction and additivity of top chains make its top chain zero. DES sends an inverse of an identity to that identity, and sends each cancellation witness to an identity. ∎

This induction also justifies the strict interpretations of the inverse constructors used in Q2: the strict inverses required at each step exist.

### Theorem 6.3

For a pasting context \(\Gamma\) and an L⁺ term \(u\) of ambient dimension \(d\geq2\),

\[
\Gamma\vdash u\ \mathrm{inv}
\quad\Longleftrightarrow\quad
|u|\text{ is an identity }d\text{-cell}.
\]

**Proof.** Proposition 6.2 proves the forward implication. For the converse, induct on the finite syntax of \(u\).

A variable has a nonzero basis chain, so it cannot satisfy the premise. A coherence-case constructor or a destructor is marked by the given rules.

For an operation-case constructor with arity

\[
\Delta=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_n,
\qquad d_i=\dim\Theta_i,
\]

its dimension is \(d=1+\sum_i d_i\).

If at least two \(d_i\) are positive, every top-degree tensor basis generator has positive-dimensional factors in at least those two positions. All top generators are mixed, so the operation is marked.

Otherwise exactly one factor has positive dimension, say \(d_k=d-1>0\). The dimension-zero factors only whisker the composite in the \(k\)-th factor. Let \(X\) be the top-dimensional generators of \(\Theta_k\), with their suspended variables in \(\Delta\) denoted by \(\widehat x\). Additivity gives

\[
c_d\bigl(|\operatorname{coh}_{\Delta,A}[\sigma]|\bigr)
=\sum_{x\in X}c_d\bigl(|\widehat x[\sigma]|\bigr).
\]

The sum includes each top generator of the pasting composite once. If the left side is zero, positivity forces every summand to be zero. Each substituted term \(\widehat x[\sigma]\) is a proper subterm of \(u\), so induction marks it. Each top tensor generator consequently has a positive-dimensional factor whose substituted term is marked. The operation-marking rule applies. ∎

**Consequence for Q2.** For compared terms of ambient dimension at least 1, any constructed connector with identity cartesian image is automatically marked. The unresolved obligation is its existence with the prescribed syntactic source and target.

### 6.4 A dimension-1 exception

Let \(I_a=1_a\). Instantiate the unary operation over \(D^1\) by

\[
U(I_a)=
\operatorname{coh}_{D^1,x\to y}
[x\mapsto a,\ y\mapsto a,\ f\mapsto I_a].
\]

Its strict image is \(I_a\), but the stated rules do not derive \(U(I_a)\ \mathrm{inv}\). Its outer constructor is an operation over a single dimension-zero hom factor; its top generator is neither mixed nor equipped with a positive-dimensional factor. The term is neither a destructor nor a coherence-case constructor. With no equations, these possibilities cannot be identified syntactically.

Nevertheless, the coherence-case constructor over \(D^1\), between \(U(f)\) and \(f\), is allowed: its endpoints have full support and equal Gray images. Substituting \(I_a\) gives an `inv` 2-cell \(U(I_a)\to I_a\).

Thus the literal marking judgment is not closed under replacing a 1-term by an `inv`-equivalent 1-term. This is not a counterexample to Q2.

## 7. An all-dimensional result using L-fullness

### Proposition 7.1

Assume the attachment's stated fullness of L on pasting contexts. If inverse-free parallel L terms \(s,t\) have equal images in \(\mathfrak F(\Gamma)\), there is an `inv` L⁺ term \(s\to t\).

**Proof.** For compared-term ambient dimension \(n\geq1\), let \(p\) be their common Gray image. Fullness applied to \(1_p\) supplies an L term \(h:s\to t\) with that identity as Gray image. Its cartesian image is an identity and its dimension is \(n+1\geq2\). Theorem 6.3 marks \(h\).

For \(n=0\), equality of the images of two variables means they are the same variable. Its identity coherence suffices. ∎

If \(\Gamma\) has at most one positive-dimensional summand \(\Theta_i\), each relevant tensor has at most one non-unit factor. Every other factor is \(D^0\), the tensor unit, so \(\pi_G\) is an isomorphism on each hom. Proposition 7.1 then proves Q2 for **inverse-free terms on those contexts**.

This differs from full Q2 in two respects: its equal-image premise is a Gray equality unless the stated restriction on \(\Gamma\) holds, and its endpoints do not use DES. It also differs from Q3, which permits two positive-dimensional summands and arbitrary L⁺ terms.

## 8. Q2 in ambient dimensions 0 and 1

### Theorem 8.1

For every pasting context, Q2 holds for compared terms of ambient dimension at most 1, including arbitrary finite inverse-destructor expressions at those dimensions.

**Dimension 0.** Terms are variables. Equal strict images imply the same variable; use its marked identity.

**Dimension 1.** A marked 1-term is an identity coherence or an iterated left/right inverse destructor of one. A 1-operation cannot be marked by the literal positive-factor rule, and a cancellation destructor raises dimension from a positive-dimensional marked term, so it cannot yield a 1-term. All marked 1-terms are therefore loops at a single 0-variable.

First construct, for each marked 1-term \(s:a\to a\), an `inv` 2-cell

\[
\eta_s:s\to I_a.
\]

For \(s=I_a\), take the identity 2-cell. Suppose \(\eta_s\) has been constructed.

For \(h=s^{-\ell}\), let \(R_h:h;I_a\to h\) be the right unitor, an instance of an ordinary coherence-case term over the walking arrow. Define \(\eta_h\) by

\[
h
\xrightarrow{R_h^{-\ell}}h;I_a
\xrightarrow{h\triangleleft\eta_s^{-\ell}}h;s
\xrightarrow{\lambda_s}I_a.
\]

Here \(h\triangleleft\eta_s^{-\ell}\) denotes left whiskering of the 2-cell \(\eta_s^{-\ell}:I_a\to s\) by the 1-cell \(h\).

For \(h=s^{-r}\), let \(L_h:I_a;h\to h\) be the left unitor and define

\[
h
\xrightarrow{L_h^{-\ell}}I_a;h
\xrightarrow{\eta_s^{-\ell}\triangleright h}s;h
\xrightarrow{\rho_s}I_a.
\]

Every displayed 2-cell is marked. A whiskering of a marked 2-cell has one positive-dimensional hom factor supplied by that cell. A vertical composite of marked 2-cells satisfies the operation-marking rule for the same reason. Thus the displayed finite composites are marked. The recursion terminates because \(s\) is a proper subterm of each inverse expression.

Now assign every general 1-term its directed edge word: a generating 1-variable contributes its edge, identities and the preceding inverse-derived loops contribute the empty word, and a chain operation concatenates the words of its arguments. This word is its strict image in the free 1-category on the generating graph. Higher-dimensional generators of the pasting context do not impose equations on these paths.

For each word \(w\), choose a canonical term \(c(w)\): the identity for an empty word, the variable for a single edge, and a fixed right-associated composite for a longer word. Construct a marked 2-cell

\[
N(u):u\to c(w(u))
\]

by induction on \(u\). Normalize inverse-derived loops using \(\eta\). For an arbitrary chain operation, replace each argument by its normal form one at a time. The required 2-cell is an operation over the chain arity with that edge replaced by a 2-disk: its two endpoint terms apply the original chain operation before and after the replacement. Their strict images are exactly the two faces of the total tensor. Its only positive-dimensional factor is supplied by the corresponding marked normalization 2-cell, so it is marked.

After all arguments have been normalized, the resulting term is inverse-free. Present that term and \(c(w)\) over the ordinary path context with one generating edge per position of \(w\), using \(D^0\) when \(w\) is empty. Both terms use that full context and have the same Gray image. A coherence-case constructor therefore compares them; substitution returns the comparison to \(\Gamma\). This step handles arbitrary primitive unary and higher-arity operations, composition bracketings, and inserted identities. It does not identify those primitive symbols judgmentally with binary composites.

For parallel 1-terms \(s,t\) with equal strict images, \(w(s)=w(t)\). The composite

\[
N(s);N(t)^{-\ell}:s\to t
\]

is the desired marked 2-cell. ∎

This proves hom-dimension 0. The hom-dimensions 1 and 2 in Q3 require further arguments.

## 9. Why the cited conservativity results do not close the remaining gap

The directly relevant destructor theory is Benjamin–Champin–Markakis's **ICaTT**, *A type theory for invertibility in weak ω-categories*, arXiv:2602.16602v2 [4]. Proposition 4.4 gives normalization of categorical terms; Proposition 6.1 and Corollary 6.2 give conservativity over CaTT contexts and types; Proposition 6.3 gives full faithfulness of the syntactic inclusion.

That proof uses computation equations for destructors of canonical invertibility structures, listed in Appendix C. The attachment's L⁺ has no such equations. Interpreting its expressions in ICaTT and normalizing them supplies no L⁺ comparison between an original expression and the normalized term. Constructing that comparison remains a separate obligation.

Forest–Mimram's Gray rewriting theorem also requires a presentation with strict inverse relations and suitable fillers of critical branchings [5, Theorem 3.4.5]. Its application here would require constructing that presentation and lifting its relations to typed L⁺ cells. The theorem itself does not perform that lifting.

The attachment's other references have these subjects:

| arXiv identifier | Current title |
|---|---|
| 2402.01611 | *Hom ω-categories of a computad are free* [6] |
| 2405.00398 | *CaTT contexts are finite computads* [7] |
| 2501.11620 | *Naturality for higher-dimensional path types* [8] |

These are relevant background, but their titles and results should not be substituted for the ICaTT destructor and conservativity theorem.

## 10. Final status of the mathematical statements

| Statement | Status established here |
|---|---|
| Q1, with clauses 1–4 exactly as written | **Disproved.** Clause 4 is impossible. |
| Least counterexample requested by Q1 | **Determined.** Compared terms \(x,y\) in \(D^1\); ambient term dimension 0, connector dimension 1. |
| Same failure in higher dimensions | **Proved.** Use \(D^{d+1}\) for each \(d\geq0\). |
| General Q2 | **Not settled.** No counterexample or all-dimensional existence proof is asserted. |
| Q2 as a route to the literal Q1 | Cannot give a positive theorem with both statements true; clause 4 must first change. |
| Q2 for ambient dimensions 0 and 1 | **Proved**, including DES terms. |
| Identity image iff marked, ambient dimension at least 2 | **Proved** from the stated rules and Steiner interpretation. |
| Equal Gray images, inverse-free endpoints, every dimension | **Proved**, assuming the stipulated L-fullness. |
| Q2 for inverse-free endpoints and at most one positive-dimensional summand | **Proved** from the preceding result. |
| Q3 for all terms of hom-dimension at most 2 | **Not settled.** The theorem above reaches hom-dimension 0. |
| Q3 for all terms on contexts with at most two positive-dimensional summands | **Not settled.** |
| Revised Q1 with invertible CaTT connectors on the left of clause 4 | A different question; **not settled here**. |

The complete negative result is the nonexistence theorem for the translation actually requested. The general weak-inverse lifting problem should not be reported as solved on the strength of that counterexample or the auxiliary lemmas.

## References

1. Thibaut Benjamin, Eric Finster, Samuel Mimram. *Globular weak ω-categories as models of a type theory*. arXiv:2106.04475v2. In particular §4.2, separating operations from coherence cells. [Primary PDF](https://arxiv.org/pdf/2106.04475).
2. Thibaut Benjamin, Ioannis Markakis. *Invertible cells in ω-categories*. arXiv:2406.12127. In particular Propositions 16 and 37. [Primary PDF](https://arxiv.org/pdf/2406.12127).
3. Richard Steiner. *Omega-categories and chain complexes*. arXiv:math/0403237v2; *Homology, Homotopy and Applications* 6(1), 2004. In particular Definitions 2.6 and 2.8 and Proposition 2.7. [Primary PDF](https://arxiv.org/pdf/math/0403237).
4. Thibaut Benjamin, Camil Champin, Ioannis Markakis. *A type theory for invertibility in weak ω-categories*. arXiv:2602.16602v2, revised 19 November 2026. In particular Propositions 4.4, 6.1 and 6.3, Corollary 6.2, and Appendix C. [Primary PDF](https://arxiv.org/pdf/2602.16602).
5. Simon Forest, Samuel Mimram. *Rewriting in Gray categories with applications to coherence*. arXiv:2109.05369. In particular §1.9 and Theorem 3.4.5. [Primary PDF](https://arxiv.org/pdf/2109.05369).
6. Thibaut Benjamin, Ioannis Markakis. *Hom ω-categories of a computad are free*. arXiv:2402.01611v3. [Primary record](https://arxiv.org/abs/2402.01611).
7. Thibaut Benjamin, Ioannis Markakis, Chiara Sarti. *CaTT contexts are finite computads*. arXiv:2405.00398v3. [Primary record](https://arxiv.org/abs/2405.00398).
8. Thibaut Benjamin, Ioannis Markakis, Wilfred Offord, Chiara Sarti, Jamie Vicary. *Naturality for higher-dimensional path types*. arXiv:2501.11620v3. [Primary record](https://arxiv.org/abs/2501.11620).
