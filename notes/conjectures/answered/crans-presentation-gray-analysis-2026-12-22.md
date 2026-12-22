# The lax Gray tensor by pairs of cells

[Problem](crans-presentation-gray-prompt-2026-12-22.md) · [Word generator and checks](crans-presentation-gray-check-2026-12-22.py)

> **Filed 2026-12-22 (thread GTEN), sanity-checked, not fully verified.** E16 is closed with no consumer (`closed-issues.md` E16): nothing in `Core.agda`/`Checks.agda` (the spec-cited modules) imports the Agda Gray tensor, which is archive-only. Checks done: the sign rule (1) (flip on odd degree of the left row, i.e. odd depth difference |x| − a in the prompt's notation) agrees with Steiner's formula as used in `TensorUnit.Pair.entF`; the boundary convention (minus = source, rows by degree, travelling-order composition) agrees with Ara–Maltsiniotis and with `GrayTensor/Free/GlobeWords`; the script runs clean ("Passed 70 boundaries, 180 binary words, 225 two-sided composites, 60 identities, 360 unit substitutions, 2 square faces"). The proofs of §§3–6 were not re-derived.

**Strict functors out of the lax Gray tensor are naturally in bijection
with Crans families. Binary composites suffice in every dimension.**

Use one boundary rule, two binary composition rules and two identity
rules. The binary words below are given by
a finite recursion on the output dimension. They involve no choices of
factorizations in the input categories. Each of the two principal pairs
occurs exactly once in its word before labelling.

The key to Q2 is the order of the induction. Before attaching an atom of
dimension $d$, establish agreement on **all** pairs of total dimension
less than $d$. This permits a globe face to land on a whole composite.
After attaching the atoms of dimension $d$, use the binary rules to extend
agreement to all pairs of that degree.

Sections 1–5 prove the presentation directly for the Ara–Maltsiniotis
tensor. Section 6 compares it with the actual pasting relations in Crans'
thesis. In particular the argument does not presuppose that Crans chose
binary relations. References are in §7.

## 1. The table to be expanded

Write $d_i^-x=s_i x$, $d_i^+x=t_i x$ for the $i$-faces, with
$d_n^\alpha x=x$ for an $n$-cell. The dimension is the **declared**
degree, even for identities. Composition is in travelling order. In a word
of degree $d$, promote leaves of degree $e<d$ by $d-e$ identities. All
binary operations in that word can then be read at degree $d$.

Index tables by degree from zero, padding with zero rows. The two entries
at the declared top coincide. Truncation $d_i^\alpha$ keeps rows below
$i$, repeats the selected entry at $i$, and zeros everything above.
For $X\#_p Y$ keep the common rows below $p$, take $(X_p^-,Y_p^+)$
at $p$, and add the rows above $p$. Identity promotion adds a zero row.

For tables $X,Y$ of degrees $n,m$ put
$$
 P(X,Y)_k^\alpha =
 \sum_{\substack{i+j=k\\0\le i\le n,\ 0\le j\le m}}
 X_i^\alpha\otimes Y_j^{(-1)^i\alpha}.
 \tag{1}
$$
In particular the parity is that of the **degree in the left factor**.
In depth notation $i=n-a$, as in the question.

Here is why this formula works even on composites. The chain map
$\widehat X:\Lambda^n\to K$ sends each globe basis element of degree $i$
and sign $\alpha$ to $X_i^\alpha$, using the common value at the top.
The table equations are precisely what makes this an augmented directed
chain map. Its image under $\nu$ classifies $X$. Apply
$\nu(\widehat X\otimes\widehat Y)$ to the globe product atom. Steiner's
Example 3.10 gives (1). Thus $P$ is always a cell, is natural under chain
maps and satisfies
$$
 P(\langle x\rangle,\langle y\rangle)=\langle x\otimes y\rangle.
 \tag{2}
$$
For strong Steiner complexes the natural monoidal comparison [AM, A.15–16]
identifies $P(X,Y)$ with the pair cell $X\otimes Y$. We use **strongly**
loop-free unital bases for tensor closure. The argument with tables in §4
only requires unital loop-free bases for $K,L$ and the product basis of
$K\otimes L$ separately.

The two finite complexes used in the rules are as follows.

* $G_n=\Lambda^n$ has a top $u$, with one basis element for each proper
  signed face. Order these as
  $s_0u,\ldots,s_{n-1}u,u,t_{n-1}u,\ldots,t_0u$.
* $H_{n,p}$, $0\le p<n$, has two such tops $u,u'$.
  Identify $t_pu=s_pu'$ and identify corresponding signed faces below
  $p$. In the list for $u$, just after $t_pu$ insert the part of the
  list for $u'$ strictly after $s_pu'$ through $t_pu'$ inclusive.
  In both lists the differential of a degree-$i$ letter, $i>0$, is
  the nearest degree-$(i-1)$ letter to its right minus the nearest one
  to its left. Vertices have augmentation one.

See [S, Examples 3.9 and 4.7]. In particular $\nu H_{n,p}$
is the walking composable pair $D^n\amalg_{D^p} D^n$. This also follows
by freeness since its atoms are exactly the two lists of globe generators
with the displayed identifications. Write $U=\langle u\rangle$ and
$U'=\langle u'\rangle$, and use $V,V'$ on the right.

## 2. An explicit word function

The following recursion specifies the entire bracketing and all whiskers.
It is a table version of [S, 5.1–5.5]. Its inputs are the
finite lists above, their Leibniz differential, and a table $Z$ of degree
$d$ in their tensor. Use lexicographic order on pairs, **reversing the
second list in odd left degree** [S, Example 3.10]. Write $A_b$ for the
atom of the pair letter $b$. Compute these tables by (1) on face lists,
or start with $(b,b)$ in degree $|b|$ and take negative and positive
parts of the differential downwards.

Let $h$ be the highest nonzero row of $Z$. Define
$W_d(Z)=S(Z,h-1,\varnothing)$, keeping the ambient degree $d$
throughout. In $S(Z,r,b)$, put
$H=A_b$ if a letter is supplied and $H=0$ otherwise. Above $r+1$ the
table agrees with $H$. A supplied letter has degree $>r+1$.

1. Compute the chain
   $$
   M=Z_{r+1}^- - H_{r+1}^-=Z_{r+1}^+ - H_{r+1}^+ .
   $$
   Make a list $b_1,\ldots,b_\ell$ of the letters of $M$ with
   multiplicity, plus the supplied $b$ if present, in the order just
   specified. If $r=-1$, return the sole letter, promoted to degree $d$.
2. For $r\ge0$ set $c_0=Z_r^-$ and, for $1\le j\le\ell$, put
   $$
   c_j=c_{j-1}-(A_{b_j})_r^-+(A_{b_j})_r^+,\qquad
   (Z_j)_i^\alpha=
   \begin{cases}
   Z_i^\alpha&i<r,\\
   c_{j-1}&i=r,\ \alpha=-,\\
   c_j&i=r,\ \alpha=+,\\
   (A_{b_j})_i^\alpha&i>r .
   \end{cases}
   $$
3. Return the left-associated word
   $$
   S(Z_1,r-1,b_1)\ \#_r\ \cdots\ \#_r\ S(Z_\ell,r-1,b_\ell).
   \tag{3}
   $$
   A singleton returns its one child.

**Verification.** The two differences defining $M$ coincide by the row
equation one degree higher, with zero differential above the top. When a
letter is present its two entries at $r+1$ have disjoint support, so the
common difference is nonnegative coordinatewise. Without a letter we are
at the highest nonzero row. Thus the list is nonempty. At $r=-1$ the
augmentation-one condition gives exactly one letter, since a supplied
atom already has augmentation one.

Above $r$ the listed atoms sum to the indicated rows of $Z$.
Consequently $c_\ell=Z_r^+$ by taking the differential. If an $r$-letter
is produced by one listed atom and consumed by another, the producer
precedes the consumer by loop-freeness at $r$ (the strong order works
at every cut). At each coordinate the increments therefore put all
additions before all subtractions. Both endpoints are nonnegative, so
every intermediate chain is nonnegative. No atom both consumes and
produces that coordinate. Each $Z_j$ satisfies the table equations at
$r+1$ by construction and at $r$ because each increment is a boundary
(with zero augmentation when $r=0$). Consecutive $r$-faces agree.
Their composite is $Z$ by the row rule. The recursive invariant holds
for each child, and $r$ decreases. This proves that (3) is a finite
word evaluating to the specified cell. Its degree-$d$ letters, counted
with multiplicity, are exactly the common top chain of $Z$, since
composition adds those chains and promotions contribute zero.

## 3. The relation schemes

Write $[W]_\kappa$ for literal substitution of $\kappa$ on pairs of
letters. In the left list $u,u'$ stand for $a,a'$ and each face stands
for the corresponding face of its label, and similarly for $v,v'$ and
$b,b'$ in the right list. Shared faces have equal labels. With $d=n+m$
the schemes for $a\in A_n,b\in B_m$ are

$$
\begin{aligned}
(\mathrm B^\alpha)\quad d_{d-1}^\alpha\kappa(a,b)
 &= [W_{d-1}(d_{d-1}^\alpha P(U,V))]_\kappa
 && (d>0),\\
(\mathrm C_L)\quad \kappa(a\#_p a',b)
 &= [W_d(P(U\#_p U',V))]_\kappa
 && (0\le p<n),\\
(\mathrm C_R)\quad \kappa(a,b\#_p b')
 &= [W_d(P(U,V\#_p V'))]_\kappa
 && (0\le p<m),\\
(\mathrm I_L)\quad \kappa(1_a,b)&=1_{\kappa(a,b)},\\
(\mathrm I_R)\quad \kappa(a,1_b)&=1_{\kappa(a,b)} .
\end{aligned}
\tag{4}
$$

Use $G_n,G_m$ in B, $H_{n,p},G_m$ in $\mathrm C_L$ and $G_n,H_{m,p}$
in $\mathrm C_R$. Take composable equal-degree operands in the indicated
variable. For clarity, in $\mathrm C_L$ the first vector in summand
$i+j=k$ of (1) is
$$
 \begin{cases}
 U_i^\alpha&i<p,\\
 U_p^-&i=p,\ \alpha=-,\\
 (U')_p^+&i=p,\ \alpha=+,\\
 U_i^\alpha+(U')_i^\alpha&i>p .
 \end{cases}
$$
In $\mathrm C_R$ use this same four-case expression in the second
factor with $V,V',j,(-1)^i\alpha$. Equations (1), (3), (4) are explicit
recursive composites in $\kappa$, identities and $\#_r$. In particular
one need not compute a functor out of a tensor to state C. The left
top chain is $u\otimes v+u'\otimes v$, the right one
$u\otimes v+u\otimes v'$. Every other letter has smaller total degree.
This last fact is essential to the induction.

For example when $n=m=1$, writing $[a,b]=\kappa(a,b)$ and suppressing
identity promotions, the two words are
$$
\begin{aligned}
 {}[a\#_0a',b]&=([a,b]\#_0[a',tb])\#_1([a,sb]\#_0[a',b]),\\
 {}[a,b\#_0b']&=([sa,b]\#_0[a,b'])\#_1([a,b]\#_0[ta,b']).
\end{aligned}
$$
In the second word the square for $b'$ occurs first. With a vertex in
the fixed variable the corresponding rule reduces by units to ordinary
preservation of $\#_p$.

**Typing.** The schemes can require definedness of the substituted words
as part of each equation. In fact B inductively makes all these words
defined. For a labelled pair of the finite lists, assign each pair atom
its $\kappa$-label in increasing total degree. Each individual list
letter has only single letters as faces. Its globe embeds by those face
letters, and the product embedding sends atoms to atoms by (2).
Consequently its attaching words can be taken to be the renamed B words.
Steiner freeness now gives a functor from this list product for **B
alone**. This proves definedness and independence of any alternative
word for the same universal table. It does not yet say what the functor
does to the table for a composite input. That equation is C.

**Necessity.** In these universal shapes (1) calculates the pair cells,
and §2 proves the equalities for B and C. Apply the tensor of the two
labelling functors and then $F$. For I use the globe map classifying the
identity of the preceding top cell. It has zero in the new top row,
so (1) simply acquires a zero row, in either variable. Labelling gives
both I equations for arbitrary inputs.

For later use, the same equations hold for $P$ in tables without a
monoidal comparison. A composable pair $X,X'$ gives a chain map from
$H_{n,p}$ by combining $\widehat X,\widehat X'$ on the two lists.
The maps agree on the seam precisely by composability. Apply $\nu$
of its tensor with $\widehat Y$ to the universal left word. Naturality
of (1) gives the claimed equation. Use the opposite placement of the
two lists for the right word.

**The weaker wording of I.** Even the formulation “is an identity”
suffices together with B. Induct on the total degree of the pair with
an identity input. For $(1_a,b)$ apply the B-only functor on
$G_n,G_m$ labelled by $a,b$
to the source of the universal identity pair just computed. In the
transported source word every proper face of $1_a$ is $a$ or one of
its faces. Any occurrence of the whole $1_a$ is paired with a proper
face $b'$ of $b$, so the functor gives $1_{\kappa(a,b')}$ there,
equal to $\kappa(1_a,b')$ by induction. Thus by B the source of
$\kappa(1_a,b)$ is $\kappa(a,b)$. An identity is determined by its
source. The other variable works identically.

## 4. From atoms to all pairs (Q2)

Let $A=\nu K$, $B=\nu L$. Work with the dimension filtration of
$\nu(K\otimes L)$. Through dimension $d-1$ the atoms present exactly
the lower category by [S, Theorem 6.1] applied to the complex cut off
above $d-1$. Its tables are precisely the tables supported in those
degrees. This justifies using all equalities between lower words before
extending to dimension $d$.

Suppose $F_{<d}$ has been constructed there, with
$$
 F_{<d}(P(X,Y))=\kappa(X,Y)\qquad (|X|+|Y|<d).
 \tag{5}
$$
Start with the empty requirement for $d=0$.

**Attach.** For $|x|+|y|=d$ put $X=\langle x\rangle$,
$Y=\langle y\rangle$. Assign $\langle x\otimes y\rangle$ the value
$\kappa(X,Y)$. If $d>0$, compute either boundary by transporting the
universal B word along $\nu(\widehat X\otimes\widehat Y)$. By (2) this
is the actual boundary. Each of its letters goes to
$$
 P(d_i^\beta X,d_j^\gamma Y),\qquad i+j<d ,
$$
allowing either face to be the whole cell. It may be a composite.
By (5) its image is exactly the corresponding $\kappa$-value. Thus
the image of the boundary is $d_{d-1}^\alpha\kappa(X,Y)$ by B.
Any expression for this boundary in lower atoms gives the same value
under $F_{<d}$. There is no degree-$d$ C or I in this step. Freeness
gives the extension $F_{\le d}$, uniquely with the prescribed atoms.

**Propagate.** Take any $X,Y$ of total degree $d$ and choose finite
expressions in atoms, identities and binary compositions, which exist
by [S, Theorem 5.6]. Promote unequal heights by explicit identities.
Induct on the sum of the two expression sizes at this fixed degree.

* If both are atoms, use (2) and the assignment.
* If $X=1_{X_0}$, use $\mathrm I_L$ at $(X_0,Y)$, (5) and the
  zero-row calculation. For $Y=1_{Y_0}$ use $\mathrm I_R$ at
  $(X,Y_0)$ instead.
* If $X=X_1\#_p X_2$, use precisely $\mathrm C_L(n,m,p)$ at
  $(X_1,X_2;Y)$. In the actual pair table this is the word of §3
  with the same labels, by necessity. Apply $F_{\le d}$. Its only
  degree-$d$ leaves are the pairs $(X_1,Y),(X_2,Y)$, covered by
  smaller expressions. All other leaves are covered by (5), regardless
  of the sizes of their face expressions. Strictness preserves the
  indicated promotions and cuts. The resulting word evaluates to
  $\kappa(X,Y)$ by that instance of $\mathrm C_L$.
* For $Y=Y_1\#_p Y_2$ use $\mathrm C_R(n,m,p)$ at $(X;Y_1,Y_2)$.
  The smaller pairs are $(X,Y_1),(X,Y_2)$ and again all remaining
  pairs have degree $<d$.

When both expressions can be split, either split suffices. One may
always process the left expression first, in which case right rules
are needed here only with an atomic left input. No confluence of a
chosen rewriting system is being assumed. Each computation gives the
value of the same functor. This proves (5) for the next stage. Taking
the union gives $F$, and uniqueness follows on the atoms.

**The square check.** Take $K=G_1\otimes G_1$ and let $X$ be the
square on edges $f,g$. Its source is the path
$P(sf,g)\#_0P(f,tg)$ and its target is $P(f,sg)\#_0P(tf,g)$.
Let $b$ be the generating edge of $\nu G_1$ in the other factor.
The two images of the boundary of $P(X,b)$ read
$$
\begin{aligned}
 s[X,b]&=[sX,b]\#_1([X,sb]\#_0[t_0X,b]),\\
 t[X,b]&=([s_0X,b]\#_0[X,tb])\#_1[tX,b].
\end{aligned}
$$
In the source, knowing the value on $P(sX,b)$ used
$\mathrm C_L(1,1,0)$ for the first displayed path at degree two.
The target uses the same instance for the other path. The pairs of
$X$ with endpoints and of vertices with $b$ are atomic here. The
third-degree attachment itself uses only B and earlier agreement.
In particular there is no assertion that the map classifying $X$
carries every face generator to a generator.

**Naturality on arbitrary shape maps.** If $f:\nu K\to A$,
$g:\nu L\to B$ label strong Steiner shapes, apply this construction
to $\kappa(f-,g-)$ and call the result $F_{f,g}$. For shape maps
$h:\nu K'\to\nu K$, $k:\nu L'\to\nu L$ one has
$$
 F_{f,g}(h\otimes k)=F_{fh,gk}.
 \tag{6}
$$
Indeed on a pair atom $(x',y')$ both values are
$\kappa(fh\langle x'\rangle,gk\langle y'\rangle)$ by agreement on all
pairs. This includes maps carrying a generator to an identity or a
composite, and simultaneous changes of both shapes. No factorization
theorem for shape maps is needed.

**Parallelism if presenting by stages.** To impose a C or I equation
of degree $d$ one can first impose B through $d$ and C and I below
$d$. In the labelled walking shapes of §3, the attachment and propagation
argument through $d-1$ already gives agreement on every lower pair.
Take either face of the right-hand word in that shape. By necessity
in the universal shape it is the B word for the composite or identity
input, now containing only lower pairs. The lower agreement therefore
identifies its value with the same face of the left side by B.
Thus the relations being imposed are parallel even before imposing
C and I at their own degree.

## 5. Arbitrary inputs and arbitrary composites (Q1, Q3)

Here is a small colimit argument, in the form of [S, Theorem 7.1].
For $A$ take the diagram of maps $S\to A$ with $S$ a globe or a
walking binary pair as in §1, with all commuting triangles. Its
colimit is $A$. Indeed a cocone to $Z$ assigns a cell of $Z$ to
each cell of $A$ by the globe components. The face and identity maps
between globes force preservation of faces and identities. The two
inclusions $D^n\to\nu H_{n,p}$ and the map classifying $U\#_p U'$
force preservation of binary composition. This gives a strict functor,
and each binary component is already determined by its two restrictions.
Conversely every strict functor gives that cocone. The same argument
applies to $B$.

By [AM, Theorem A.15] the tensor preserves colimits separately. Hence
$A\otimes B$ is the colimit of $S\otimes T$ over the product of the two
diagrams. Given $\kappa$, its pullbacks along all $f:S\to A,g:T\to B$
satisfy (4), since these are equations in faces, identities and
compositions. Section 4 gives the functors $F_{f,g}$, and (6) makes
them a cocone. The induced $F:A\otimes B\to E$ has the required value
on each pair by the component on its two classifying globes. Any such
$F$ restricts to the same cocone by uniqueness in §4. This proves the
bijection, natural in all three variables.

For any finite pasting with a specified strict composite, choose a
binary expression for it, inserting identities when necessary. At
each node use the corresponding rule in (4). The induction measure
of §4 works also for both variables pasted at once. If expressions
are changed, the expansions still evaluate to $F$ on the same pair
cell. This also handles equations specific to the input categories,
since labels are actual cells. There is no assumption that arbitrary
strict categories have free generating sets. The only generation
induction used to obtain $F$ was in free shapes. This proves binary
sufficiency. It makes no claim of logical independence of each
individual instance.

## 6. Comparison with Crans' pasting presentation

There is a distinction between the formulation in the question and
the indexing in the primary source. Write $\boxtimes$ for the product
of [C, §7]. In §7.1 the generators are pairs labelled on products of
globes. In §7.2 the composition relation takes a labelled **round**
pasting $R$ in one variable and a globe in the other. It relates
the product pasting to the version with its top replaced by the
generator for the composite. There are also identity relations and
the versions in the other variable. Proposition 7.3 discusses the more
general well-formed loop-free pastings. [AM, Remark A.17] records
agreement of the products. Here is a check that identifies the actual
generators and accounts for the relations, independently of that remark.

We use the pasting presentation and its inductive typing in [C, §§7.1–7.3,
in particular Lemmas 7.4–7.8], and separate cocontinuity from [C,
Theorem 11.1]. The following two observations explain the comparison.

1. In a $\nu$-target the top chain of a realized $k$-pasting is the
   sum of the top chains of its $k$-dimensional pieces, counted by
   occurrence. Indeed a binary cut below $k$ adds the two chains,
   an identity contributes zero, and the common gluing face has
   dimension $<k$. Apply this along a pasting decomposition. To read
   row $i$ of sign $\alpha$, do the same for the $i$-face pasting.
   Two **parallel** cells with the same top chain are equal, because
   the faces supply every lower row.
2. In the $i$-face of sign $\alpha$ of Crans' globe product of degrees
   $n,m$, the $i$-pieces are precisely one for each $r+s=i$ in range,
   with signs $\alpha,(-1)^r\alpha$ on the two faces (the top of a
   factor has only one label). This is [C, Lemma 5.5], with the
   beginning/end convention of §5.2. Thus the boundary pastings
   compute exactly the lower rows of (1).

For strong Steiner $S=\nu K,T=\nu L$, send the generator for $X,Y$ to
$P(X,Y)$. This defines a functor
$$
 J_{S,T}:S\boxtimes T\longrightarrow \nu(K\otimes L)=S\otimes T.
$$
Here are the details of the check in increasing dimension. Once lower
labels and equations are respected, the prescribed generator boundaries
are realized pastings. Observations 1–2 compute all their rows and
give precisely the faces of the proposed image. For the relations in
that dimension, their sides are parallel by the lower-dimensional
typing of the presentation. In particular the top replacement keeps
the same boundary. For a $p$-pasting $R$ with realization $f$ and a
$q$-cell $Y$, its product with the $q$-globe has exactly the
$(p+q)$-pieces $(e,v)$ for $e$ a $p$-piece of $R$ and $v$ the globe
top [C, §6 and §7.2]. Write $|X|_{\rm top}$ for the common chain at
the declared degree. The image of the product has top chain
$$
 \sum_{e\in R_p}|f(e)|_{\rm top}\otimes |Y|_{\rm top}
   = |f(R)|_{\rm top}\otimes |Y|_{\rm top}
   = |P(f(R),Y)|_{\rm top}.
$$
The first equality uses observation 1 in $S$ itself. The right-variable
relation gives the same calculation with the fixed chain on the left.
For an identity both chains are zero and the source is the prescribed
one by the identity calculation in §3. This proves every relation.
The use of parallelism here is important. Top chains alone do not
determine unrestricted cells. By [C, §7.3] and naturality of the pair
cell, $J$ is natural for all strict maps between these shapes.

**On two globes $J$ is invertible.** In the other direction assign
each atom of the AM product to the corresponding Crans generator for
the two globe letters. To check freeness inductively, take as attaching
words the actual Crans boundary pastings expressed by binary cuts.
These are words in lower letter pairs. In the AM product they are
defined and give the required faces by the preceding calculation of
$J$. Equivalently, apply $J$ to those pastings and then the inverse
already constructed on lower atoms. Their images in the Crans product
are the defining boundaries. This gives a functor inverse on AM
atoms and on all Crans generators for pairs of globe letters. Every
cell of a globe is a letter or an iterated identity on one, so the
identity relations give the inverse on all generators. This proves
the assertion by the two presentations.

**Extension.** The walking binary shapes are pushouts of globes.
Naturality for the gluing maps and separate cocontinuity of both
products imply that $J$ is an isomorphism first on binary shape–globe
pairs, then on all pairs of the shapes in §5. Take the colimits of
§5 in both variables. The resulting natural isomorphism
$A\boxtimes B\cong A\otimes B$ sends each Crans generator to the
specified AM pair cell by naturality on its classifying globes.
Consequently the binary rules imply the actual round-pasting relations
as well, and conversely. This comparison does not require a product
of two arbitrary pasting schemes to be a pasting scheme.

## 7. Sources and finite checks

* [S] R. Steiner, *Omega-categories and chain complexes*, HHA 6 (2004),
  175–200, <https://arxiv.org/pdf/math/0403237>. Examples 3.9–3.10
  and 4.7 give the walking shapes, parity and tensor order. See
  5.1–5.5, Theorems 5.6, 5.11 and 6.1 for decomposition,
  the equivalence on good bases and the atom presentation. Theorem 7.1
  gives the colimit argument.
* [AM] D. Ara and G. Maltsiniotis, *Joint et tranches pour les
  ∞-catégories strictes*, Appendix A, Theorem A.15, A.16 and
  Remark A.17, <https://arxiv.org/pdf/1607.00668>.
* [C] S. E. Crans, *Pasting schemes for the monoidal biclosed structure
  on ω-Cat*, chapter 3 of *On combinatorial models for higher dimensional
  homotopies* (1995), <https://ncatlab.org/nlab/files/thten-crisp.pdf>.
  Section numbers refer to the standalone chapter. The relevant
  presentation is on pp. 37–44.

The companion script generates individual words, for example

~~~sh
python3 crans-presentation-gray-check.py left 2 1 0
python3 crans-presentation-gray-check.py right 1 2 1
python3 crans-presentation-gray-check.py
~~~

The arguments after the side are $n,m,p$. The last command tests
$0\le n,m\le5$. It constructs product atoms from the signed Leibniz
differential independently of (1), checks all cuts by recomposing the
words, compares expansions in both orders on pairs of binary composites,
and substitutes units on either side of each cut. It also substitutes
the square into both $(2,1)$ boundary words and compares with the
three-cube computed from the differential.

The run passed 70 boundary words, 180 binary words, 225 two-sided
composites, 60 identity equations, 360 unit substitutions and both
square-face checks. These are finite checks of the formulas. The
all-dimensional argument is in §§1–6.
