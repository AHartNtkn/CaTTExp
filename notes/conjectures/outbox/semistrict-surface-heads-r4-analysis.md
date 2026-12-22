# Round 4 — conservativity by collapse of raw inhabitation

**Yes, the conversion is conservative for the signature in Q1 as stated.** In every finite raw context **every well-formed raw type already has a raw inhabitant**. In positive dimension one can even get an `inv` inhabitant. There is no least failing dimension. The same answer holds with the mark rules closed under ≈.

This is a defect in the underlying theory. **The added source test still allows a marked map from a sort over an arbitrary base into an unbased sort.** The proof below takes the raw goal alone as input. It never reads the converted derivation.

This answers the [revised round 4 at 0ae49b04](https://github.com/AHartNtkn/CaTTExp/blob/0ae49b04243943f57f0c6729ae97624bc01f8ad0/notes/conjectures/outbox/semistrict-surface-heads-r4.md), including the restriction added in #1477. It also covers the original question and either written convention for FULL and SUB. Section 1 gives the new example. Section 5 separates the syntactic condition in the question from preservation of limits **in the actual slices**.

**Scope after #1481.** [The separate kernel note, §34.5, “Exact condition”](https://github.com/AHartNtkn/CaTTExp/blob/a97aed1f/notes/kernel-soundness.md#345-early-warning-from-the-4-check-init-with-marked-operations) expressly bans a sort over a different base as a marked source. That sentence is absent from the outbox question even after #1477. It excludes the $d$ below, including the variant using a singleton limit. Thus the result answers the written question. Conservativity with the additional slice restriction is unresolved by this proof.

## 1. A point of any object, with the revised source test

Fix any raw context $\Gamma$ and any $\Gamma\vdash B:\star$. More generally let $W$ be any object over $\Gamma$. Take two distinguished sorts in the following finite context.

$$
\Delta_{B,W}=\big(
X:\star,\ a:X\to B,\ Y:\star,
(d:X\to Y)^{\mathrm{inv}},\ p:W\to Y
\big).
$$

Here $a$ is the **structure map** of the sort $X$ over $B$. The sort $Y$ is unbased. Check positivity before using any rule.

* The question allows a fixed base separately for each sort. There are no operations into $X$, so no operation needs a companion over $B$. In particular $p$ requires no pre-existing map $W\to B$.
* Both operations target $Y$ itself. The only marked operation is $d$. Its source is **the sort $X$ itself**, the first allowed case of the target condition. It contains no arbitrary constant. The source of the unmarked $p$ is independent of both sorts. All occurrences are covariant.
* In the ordinary source grammar a sort is the identity expression. Equivalently, if one wants an explicit finite limit around every source occurrence, replace $X$ in the source of $d$ by the limit of the one-vertex diagram $X$. It meets both tests. Insert its projection to $X$ after the inverse of $d$ below. The main argument uses only the resulting point.

Write $M_X=\forall\Delta_{B,W}.X$ and $M_Y=\forall\Delta_{B,W}.Y$. Use the instance “$\Phi=X_i$ gives initial models” of §2. Its generic model has fields

$$
a_M:M_X\to B,\qquad d_M:M_X\to M_Y,\qquad p_M:W\to M_Y.
$$

In detail, $a_M$ is the structure map of the based carrier. This is where the **model** part of the stated instance matters. A model substitutes for the entire context, including the base map. Merely postulating two objects with legs and dropping the assertion that they carry the generic model would give a different rule. The operations into $Y$ are $d_M=\Lambda_{\Delta_{B,W}}(\pi^X_{\rm gen}\,;d)$ and $p_M=\Lambda_{\Delta_{B,W}}p$, with apexes $M_X,W$ over $\Gamma$. The one-vertex cone bodies are maps into $Y$. **BREP-mark** gives $d_M\ \mathrm{inv}$. No substitution realizing a model in $\Gamma$ is a premise of forming the initial model.

By DES we have the raw term

$$
b_{B,W}=(p_M\,;\,d_M^{-l})\,;\,a_M:W\to B .
$$

In particular $b_B=b_{B,\top}$ is a point of any $B$. Take $B$ to be the empty colimit. In the intended semantics even the existence of a model of $\Delta_{B,\top}$ would force a point of the empty object.

**Earlier version.** Before #1477, one could simply use $(Y, (d:B\to Y)^{\mathrm{inv}}, p:\top\to Y)$, obtaining $p_M\,;\,d_M^{-r}$ by intro, mark and DES. See also the [independent warning in §34.5](https://github.com/AHartNtkn/CaTTExp/blob/ff00160b35002f407acd6e42262b1b5868b9970a/notes/kernel-soundness.md#345-early-warning-from-the-4-check-init-with-marked-operations). The revised argument uses the based sort in place of that constant source.

There are two useful consequences.

1. **Every positive-dimensional term has a mark derivation in the stated rules.** Given $t$ in $\Gamma$, form $F=\mathrm{Full}(\top\,;x.t)$ with the constant body obtained by weakening. Take the actual point $b_F\,;\,\iota_F$ of $\top$. FULL-mark applies with the inclusion literally last. Substitution in a weakened term gives back $t$ literally. This is a finite derivation, since forming $F$ requires only typing of $t$ and the construction of $b_F$ uses no FULL-mark premise. This argument uses the inference rule as stated, irrespective of whether a particular pattern matcher can recover a discarded argument.
2. **There is a marked map $e_B:B\to\top$.** Take the empty-cone map and apply the preceding consequence. In fact we only need this map to admit a retraction up to a marked comparison, as shown in §5.

## 2. Filling after postcomposition

For raw parallel $n$-cells $x,y$ with $n\ge 1$, write $x\sim y$ for the existence of a raw marked $(n+1)$-cell from $x$ to $y$. This relation is symmetric by DES, transitive by composition, and preserved by whiskering. Only the existence of terms is asserted.

Suppose the outer objects of $x,y$ are $W,B$. Then

$$
x *_0 e_B \sim y *_0 e_B .
$$

Indeed the two terms are parallel with outer target $\top$. Use BREP for the empty bound context and empty diagram, with $k=n$ in Λ on cells. The $(k-1)$-cells between maps are exactly these two absolute $n$-cells. There is one empty transfor with the required boundary, since there are no diagram variables even at the higher faces. Its top mark condition is vacuous.

It remains to cancel $e_B$. Whiskering back by its inverse alone would give a cell between $((x *_0 e_B)*_0 e_B^{-r})$ and the analogous expression for $y$. In general these terms have different written boundaries from $x,y$. Sections 3–4 give the raw cancellation argument, with the Gray direction made explicit.

## 3. Raw comparisons with corrected boundaries

Use diagrammatic order throughout. At cut $i$ use the usual binary composition and its one-sided whiskerings on globes. Thus in $z *_i v$, $v$ has dimension $i+1$ and $z$ has dimension $m\ge i+1$. Above dimension $i+1$ the immediate faces are the same whiskerings of the immediate faces of $z$. These are operation heads on the two globes pasted at $i$, chosen recursively with exactly those faces. Their images are the total cells, since one factor is just a single step at the cut. The left versions have the same convention.

Here are the three pairs of expressions $F_0(z),F_1(z)$ to be compared. The letters other than $z$ are fixed for a given pair.

| Family | $F_0(z)$ | $F_1(z)$ | Extra data |
|---|---|---|---|
| A | $(z *_i v)*_i r$ | $z *_i(v *_i r)$ | composable $(i+1)$-cells $v,r$ |
| Q | $z *_i u_0$ | $z *_i u_1$ | $q:u_0\to u_1$ of dimension $i+2$ |
| U | $z *_i 1$ | $z$ | identity on the matching $i$-face |

For $i>0$ also use the left versions, reversing the order at cut $i$ throughout, so A starts with $r *_i (v *_i z)$. We need only the right versions at $i=0$.

### 3.1 The recursion

Write $s_j z,t_j z$ for the $j$-source and $j$-target. For each family let $a_m=0$, except for Q at $i=0$ where $a_m=(m-1)\bmod 2$. Construct

$$
K_m(z):H^{a_m}_m(z)\longrightarrow H^{1-a_m}_m(z).
$$

To compute $H_m^b(z)$ start with $F_b(z)$. For $j=i+1,\ldots,m-1$ in increasing order replace the current $D$ by

$$
\begin{cases}
D *_j K_j(t_j z) & b=a_j,\\
K_j(s_j z)*_j D & b\ne a_j .
\end{cases}
$$

At $m=i+1$ there are no adjustments. In higher dimensions, just before cut $j$, the two $j$-faces on branch $b$ are $H_j^b(s_j z)$ and $H_j^b(t_j z)$. This follows by taking faces through the earlier whiskerings, whose fixed factors use only faces below $j$. The displayed operations therefore type, and both branches now have source $H_j^{a_j}(s_j z)$ and target $H_j^{1-a_j}(t_j z)$. They leave all lower faces fixed. This proves literal parallelism. The adjustments on each branch are identical for parallel inputs $z,z'$.

### 3.2 Producing the heads

Work first on fresh globes, then substitute. In A paste an $m$-globe and two $(i+1)$-globes at cut $i$. In U use the $m$-globe alone. In Q paste the $m$-globe and an $(i+2)$-globe at $i$. Use the indicated order of factors. These are pasting contexts. All faces used to declare heads here are pure. Variable use includes the type of a term, as in CaTT. In particular the top variable of a globe uses the whole globe.

* **A and U.** The two images agree by associativity or the unit law. Inductively the earlier $K_j$ have identity image, so the adjustments preserve this equality. Both branches use every variable, as the unadjusted expressions already contain all the maximal globe generators with their boundaries. The variable-form coherence rule gives $K_m$ with identity image.
* **Q in the bottom dimension $m=i+1$.** Use $z *_i q$, or $q *_i z$ on the left. This is the ordinary whiskering operation.
* **Q with $i>0$ and $m>i+1$.** In the single strict hom the first adjustments express interchange. For the right version the images agree by
  $$
  (z *_i u_0)*_{i+1}(t_{i+1}z *_i q)
  =
  (s_{i+1}z *_i q)*_{i+1}(z *_i u_1)
  $$
  with the lower cells extended by identities in the image. The left version is the same strict interchange with the two cut-$i$ factors exchanged. All later adjustments have identity image inductively. Each branch uses $z$ and, through the first adjustment, $q$, hence all variables. This gives the coherence heads.
* **Q with $i=0$.** Use the forward tensor operation, as verified next. In particular no strict interchange between adjacent homs was used.

### 3.3 Checking the outer Gray direction in every degree

For $m=2$, the source and target of $K_2(z)$ are respectively

$$
(s_1 z *_0 q)*_1(z *_0 u_1)
\quad\longrightarrow\quad
(z *_0 u_0)*_1(t_1 z *_0 q).
$$

In general put $d=m-1$. In the hom the total cell is the atom of $Z\otimes Q$ on $D^d\otimes D^1$, where $Z$ is the top generator of the first hom globe and $Q$ is the edge with endpoints $U_0,U_1$. For $d>0$ its differential is

$$
(tZ-sZ)\otimes Q+(-1)^d Z\otimes(U_1-U_0).
$$

The negative and positive parts are disjoint. Hence the two face top chains, in source then target order, are

$$
sZ\otimes Q+Z\otimes U_{a_m},
\qquad
tZ\otimes Q+Z\otimes U_{1-a_m}.
$$

These are exactly the top chains of the adjusted branches. All adjustments below cut $m-1$ leave the top chain of $z *_0 u_b$ unchanged. At cut $m-1$, $a_{m-1}=1-a_m$, so branch $a_m$ prepends the comparison at the source and the other appends the one at the target. Their top chains follow by induction from the preceding tensor operation.

For clarity, the lower rows agree too. At $d=0$ the whisker has the required endpoints. At $d>0$ the common lower boundary of the constructed branches is the source of $K_{m-1}(s_{m-1}z)$ and the target of $K_{m-1}(t_{m-1}z)$ by §3.1. For the tensor atom these are exactly the corresponding lower faces. Indeed in hom degree $0\le j<d$ its sign-$\epsilon$ row is

$$
Z_j^\epsilon\otimes U_{(-1)^j\epsilon}
\; +\; Z_{j-1}^\epsilon\otimes Q ,
$$

where $U_-=U_0$, $U_+=U_1$, $Z_j^\epsilon$ is the signed globe face and the second summand is omitted at $j=0$. This is the globe tensor table, obtained by iterating the signed differential above. For instance the negative row at height $j>0$ has differential

$$
(Z_{j-1}^+-Z_{j-1}^-)\otimes U_{(-1)^j(-)}
+ (Z_{j-2}^+-Z_{j-2}^-)\otimes Q
+ (-1)^{j-1} Z_{j-1}^-\otimes(U_1-U_0),
$$

with the middle summand absent at $j=1$. Cancelling the terms at the shared endpoint gives exactly the positive row minus the negative row at height $j-1$, with disjoint supports. The table gives the same negative rows on replacing $Z$ by $sZ$ and the same positive rows on replacing it by $tZ$, up to their respective boundary heights. Thus the two raw endpoints have precisely the required images in $\nu$, and the operation clause supplies $K_m$. This checks the entire table without assuming that an arbitrary cell is determined by its top chain alone.

## 4. Cancellation and conclusion

**Cancellation lemma.** For parallel $n$-cells $x,y$, $0\le i<n$ and a marked $(i+1)$-cell $v$ in position, one has

$$
x *_i v\sim y *_i v\quad\Longrightarrow\quad x\sim y .
$$

For $i>0$ the analogous statement holds on the left. Prove these statements together for fixed $n$, in decreasing order of $i$.

First, each family in §3 gives the implication

$$
F_0(x)\sim F_0(y)\quad\Longrightarrow\quad F_1(x)\sim F_1(y)
$$

whenever its comparisons are marked. Indeed, whisker the given witness by exactly the adjustments for branch 0, obtaining $H_n^0(x)\sim H_n^0(y)$. Compose with the two $K_n$ comparisons, using DES on the one pointing the wrong way, to get $H_n^1(x)\sim H_n^1(y)$. Now remove the branch 1 adjustments in reverse order. Each is whiskering by the **same** marked $(j+1)$-cell for both inputs, at $j>i$. The inputs just before that whiskering are parallel because their lower faces depend only on the common boundary. Thus each removal is the induction hypothesis, on the indicated side. At $i=n-1$ both lists are empty. This proves the implication with no assumption about cancellation at the current cut.

For right cancellation set $r=v^{-r}$ and use $q=\rho_v:v *_i r\to 1$. Whisker the hypothesis once more by $r$. The three successive applications of the implication compare the values at $x$ and $y$ of

$$
(z *_i v)*_i r
\quad\rightsquigarrow_{\rm A}\quad z *_i(v *_i r)
\quad\rightsquigarrow_{\rm Q}\quad z *_i 1
\quad\rightsquigarrow_{\rm U}\quad z .
$$

For left cancellation use $r=v^{-l}$ and $q=\lambda_v:r *_i v\to 1$, starting with $r *_i(v *_i z)$. All comparisons are marked by §1. This finishes the descending induction. The arrows in this display record implications between existence statements, with no conversion of types.

Apply the lemma at $i=0$ to §2. This fills every sphere of parallel positive-dimensional terms. For the remaining cases, a map from any object $W$ to $B$ is the composite of the empty-cone map $W\to\top$ with $b_B$, and $\star$ is inhabited by $\top$. The map is marked by §1. These cases exhaust the type grammar, proving Q1. Every construction is finite. In particular, invoking §1 to mark an already constructed term never invokes cancellation or the theorem being proved.

## 5. Scope and the role of marks (Q2)

The proof uses just the following fragment.

* The empty diagram gives $\top$, maps into it and fillers with fixed boundary in all dimensions. The one-vertex diagram gives ordinary map bodies. No computed component at a coherence occurs. Hence every admissible choice of Π, transfor templates and descent templates works.
* The generic-model instance provides the carrier over the base, and its mark rule permits the two-sort example in §1. DES provides actual reverse terms and directed cancellation witnesses. The rule that marks any composite of marked maps follows from the stated free-image test. Neither detection of a semantic equivalence by the mark judgment nor an equality of inverse terms is assumed.
* FULL for a weakened cell and the single binary point ending in its inclusion suffice for the elementary marking argument. No stability of pattern matching under any relation is needed. SUB, DESC and cylinder actions have no role.

### Optional variant without the constant FULL argument

For **ordinary inhabitation**, FULL can also be avoided using the initial-model recursor as a strong model morphism. This variant explains why restricting FULL to point-dependent predicates would leave the problem.

Given any $f:W\to B$, take the model $X=Y=B$, $a=d=1_B$, $p=f$. The two recursor components $r_X,r_Y$ give marked comparisons

$$
r_X\,;1_B\sim a_M,\qquad
d_M\,;r_Y\sim r_X\,;1_B,\qquad p_M\,;r_Y\sim f .
$$

These are the over-base condition and the two operation comparisons (with unitors as necessary). It follows that $b_{B,W}\sim f$. Replace $a_M$ in its definition by $d_M\,;r_Y$, reassociate, cancel $d_M^{-l}\,;d_M$ by $\lambda_{d_M}$ and use the last comparison. Thus **any two parallel maps** are joined by a marked cell, via the same $b_{B,W}$. With $W=B$ take the maps $e_B\,;b_B$ and $1_B$, where $e_B$ is the empty-cone map. This yields a marked $q:e_B\,;b_B\to 1_B$.

In the outermost right cancellation in §4 use $r=b_B$ and this $q$ in place of the DES data for $e_B$. Whiskering a higher marked witness by an arbitrary map preserves the mark. No mark on $e_B$ or $b_B$ is used. Recursive cancellations are only at inner cuts and still use DES. To check the comparison marks directly, the coherence cases have identity image and the bottom Q comparison is a whiskering of a marked law. For higher outer Q use [Ara–Lucas, Proposition 6.4](https://arxiv.org/abs/1909.13564), that a tensor of cells with an invertible positive-dimensional factor is invertible. The second hom factor is the marked $q$. After adjoining its inverse in the mark test, enriched composition sends the invertible tensor to an invertible cell. This marks every needed $K_j$. The witnesses in §2 are marked by Λ on the empty family. The variant gives all requested inhabitants, without asserting that every map itself is marked.

### Scope

**Class covered.** Any extension with the same globular type grammar retaining this fragment in arbitrary ambient contexts has the same conclusion, with arbitrary additional heads, binders, side conditions on the new rules and computed shapes. More abstractly one needs a raw object $T_0$ with maps into it, marked fillers between parallel positive-dimensional cells into it, and a marked map from each object to $T_0$, together with the Gray whiskering, comparison marks and DES used in §§3–4. The marked maps give maps back by DES. This suffices for conservativity of inhabitation under *any* extra conversion rule on the original goals. It says nothing about obtaining a raw representative of a given surface term with a prescribed label.

**Design consequence.** The new syntactic test misses a change of base. For an operation into the unbased $Y$, the source $X$ denotes the functor
$$
(\mathcal C/B)\times\mathcal C\longrightarrow\mathcal C,\qquad ((X\to B),Y)\longmapsto X .
$$
It sends the terminal pair $(1_B,\top)$ to $B$, which need not be terminal. In its own slice the identity on the $X$ coordinate would preserve limits. Forgetting to the ambient category loses even the empty limit. This explains why checking only the syntax around each sort misses the example.

To block this use of BREP, check limit preservation of a marked operation’s source **as a functor into the destination base category**, including all base changes. In particular one cannot use an arbitrary underlying based sort directly as a marked source into an unbased sort. The same distinction matters for the target grammar. The question states the syntactic test and imposes the over-base condition on operations **into** a based sort. A stronger rule requiring actual limit preservation across bases would be a different question. No sufficiency of that change for the conversion theorem is claimed. Closing the written FULL or SUB patterns under ≈ leaves the present proof intact.

## 6. Reproducible finite checks

Use the native checker at 0ae49b04. Build from the repository root and run the following commands in a shell with Python 3 and Cargo. The generated file can go in any fresh scratch directory.

```sh
cargo build --locked --manifest-path checker/Cargo.toml
out=notes/conjectures/outbox
base=semistrict-surface-heads-r4
checker/target/debug/kcheck --quiet "$out/$base.ktt"
scratch=$(mktemp -d)
python3 "$out/$base-check.py" 8 > "$scratch/pads.ktt"
checker/target/debug/kcheck --quiet "$scratch/pads.ktt"
```

* The handwritten file gives **25 items, 0 failed**. Its historical one-sort part checks a point of an arbitrary object, a point of the empty colimit and a filler between arbitrary parallel maps. Removing the mark from $d$ rejects the inverse at the expected DES premise. A checker implementing the source restriction should reject that historical example itself. The native checker covers only one-sort initial models. For the two-sort proof the file checks the point and recursor pastes with the generic fields and comparisons abstracted as parameters, including a negative control without the mark. Admission of the based context and the generic model instance are checked on paper in §1.
* The generator gives **289 items, 0 failed**. It tests all three comparison families through $m=8$ at every cut and side used, including seven negative controls reversing the outer Q direction. It also builds the **16** full recursive cancellation terms for $1\le n\le4$ with a marked whiskering factor and even an unmarked input witness. The native DES law builder has built-in compositions only through cut 3, so above $n=4$ the tests cover the heads alone.

These are finite checks with the native implementation. The empty-transfor argument at arbitrary height and the unbounded induction are paper proofs.
