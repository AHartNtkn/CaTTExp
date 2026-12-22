# Parallel comparisons and the dependence on choices

For the full signature of *Translating open derivations into closed binder syntax*, **every parallel pair with equal erasure admits a marked comparison**. In particular no upper bound on η is needed for the comparison of high cells. The argument uses β in the dimension of the given pair. It starts with two well-typed terms with exactly the same boundary. The counterexample in *The first obstruction to translating closed binders* explains why these hypotheses can fail before there is an opportunity to use the comparison.

**Independence of admissible choices fails even at a single map-level meeting.** Section 4 gives two constructions with the same closed ends and distinguishes their translations by a strict 2-category. This also distinguishes their erasures.

## 1. Cancelling a common whisker

Write $u\sim v$ when a marked cell from $u$ to $v$ is derivable. We use the following rule in any iterated hom. Whiskering parallel cells on either side by an equivalence reflects $\sim$. A chosen inverse on the side being used and a marked contraction of the resulting composite to the identity suffice. In particular one can cancel a common marked factor at any positive cut, even if the cells being compared have many more dimensions than that factor.

Here are details ensuring that this is a **term construction**. They specialize Fujii–Hoshino–Maehara, *ω-weak equivalences between weak ω-categories*, Construction 3.2.4 and Lemmas 3.2.6–7, <https://arxiv.org/pdf/2406.13240>. Use ordinary CaTT pasting contexts, then substitute the given cells. Denote composition at cut $i$ by $*_i$, in execution order.

**Changing a pure pasting instruction.** Suppose two instructions $F,G$ take the total composite of the same pasting diagram of dimension $n$, with the same oriented boundary diagrams. In the use below the diagram contains one varying $n$-cell $v$, with all lower data fixed, and $v'$ is parallel to $v$. Given a marked cell $F(v)\to F(v')$, one obtains $G(v)\sim G(v')$. Here is the padding procedure.

* Starting with $F$, make its lower boundaries agree with $G$ in order of increasing dimension. If the boundaries through dimension $i-1$ agree, the two $i$-sources are parallel full terms on the same source diagram, and likewise at the target. Take pure coherences from the desired source to the current source and from the current target to the desired target. Whisker at cut $i$ on both sides by these pads. Equal object boundaries can be left alone.
* For $i<n$ the pads use only common lower data. Whisker the supplied comparison by the same pads. Fullness on successive boundary diagrams persists because the old composite is retained and the pads use only its faces. After the last boundary agrees, compare each padded $n$-term with its prescribed $G$ by pure coherence on the whole diagram. Compose in the needed directions.

The instructions used here are reassociation, composition with an identity versus the original cell, and the two orders of the interchange below. For the identity case use the original disk as arity and form the identity on its face. For interchange the arity is the string of a 2-disk and an $n$-disk joined at an object. Each order uses both top generators and its lower faces compose the corresponding boundaries. Thus the pads are available by the CaTT full-support rule, including when the actual input cells arise from binder heads. The diagrams are generic before substitution. In particular this procedure never invokes a filler for an arbitrary sphere in the ambient context.

**Cancellation.** For a left whisker $u$ choose $\bar u$ with marked $q:\bar u *_0 u\to 1$. Suppose $u *_0 v\sim u *_0 v'$ for parallel $n$-cells. Whisker by $\bar u$ and change the instruction to $(\bar u *_0 u)*_0(-)$. At $n=1$ compose with $q$ whiskered by the respective maps and use unitors. For $n>1$ put $s=s_1v=s_1v'$ and $t=t_1v=t_1v'$. Postcompose both sides at cut 1 with $q *_0 t$. For each input $w=v,v'$ change the instruction on the joint disk diagram from

$$
 ((\bar u *_0 u)*_0 w)*_1(q *_0 t)
 \quad\text{to}\quad
 (q *_0 s)*_1(1 *_0 w).
$$

Here the source and target of the generic 2-disk receive $\bar u *_0 u$ and $1$ under substitution. The operation produces a marked comparison between the two **new** composites, including lower boundary corrections when $n>2$. Cancel the common marked $q *_0 s$ by induction in the hom, where the varying cells have dimension $n-1$. Padding for the identity whisker now gives $v\sim v'$. For a right whisker use $q:u *_0\bar u\to1$ and change
$(w *_0(u *_0\bar u))*_1(t *_0 q)$ to $(s *_0 q)*_1(w *_0 1)$, then use the same induction. Working in a hom just suspends the pure arities and shifts the cuts.

Every new comparison uses a structural coherence, a whiskering of a marked cell, a marked contraction, an inverse, or a composite of these. Hence the construction supplies the syntactic mark. No inference from semantic invertibility back to a mark is required.

## 2. A common target for the model slot

Let $R,N$ be parallel $k$-cells, $k\ge1$, with $UR=UN$. Write $D,B$ for their literal object ends and take the entire ambient context as parameters $P$. We need a map $e:B\to B^0$ cancellable on the right, where $B^0$ is the canonical closure of $UB$ over $P$. This ensures that a model slot with ambient source $B^0$ accepts the intended arguments even when the slot telescope is closed canonically. For $B=B^0$ take the identity, or omit this whisker.

Here is the construction for any two closures $B_1,B_2$ of one ∀. Close the **common open** telescope in $P$ once, recursively closing its ambient object sources. The recursion terminates on smaller objects. Use its generic model for both fresh projection heads $p_i$, declaring their sources to be $B_i$. Their argument telescope is common. This is valid by erasure over $P$ regardless of the two original entry closures. Write

$$
 E_{ij}=\Lambda_{B_j}(1_{B_i}\,{;}\,p_i):B_i\to B_j .
$$

All four maps have the same erasure. The endomorphisms $E_{ii}$ have marked contractions to $1_{B_i}$ by η with these declared faces. For parallel maps $f,g$ of equal erasure ending at $B_i$, use $\eta_f^-$ followed by $\eta_g$ with a shared declared $\Lambda(f\,{;}\,p_i)$. This is a marked comparison. Apply it to

$$
 E_{ij}\,{;}\,E_{ji}\quad\text{and}\quad E_{ii}\,{;}\,E_{ii}.
$$

Whisker the two endomorphism contractions and use a unitor. This gives the required marked contractions for both orders of the two maps. In §1 the maps themselves need only these inverse data. Take $B_1=B$, $B_2=B^0$, $e=E_{12}$.

For clarity, when given one of the original models, a change of source $S_1\to S_2$ in its telescope acts contravariantly. Replace $a:S_1\to X$ by $E_{21}\,{;}\,a:S_2\to X$ for the source pair. Keep the sorts and maps between sorts. The two composites are related to the initial model entrywise by the contractions above. The telescope has no later entry depending on a map. This transport is available, but in constructing $E$ we need the same open projection on both sides, so we use the common fresh arity and the declared sources.

## 3. One β construction for all $J_k$

Take $H=\forall(Y,y:B^0\to Y).Y$ and use the model $\sigma=(B^0,1_{B^0})$. For $w=R,N$ form the body

$$
 d_w=(w *_0 e)*_0 y
$$

over the generic model of $H$. When $B=B^0$ the first whiskering may be omitted. The two bodies have identical proper faces, and their erasures agree **before supplying the model**.

Choose a single written top abstraction $h=\Lambda_H d_R$. Use it in the β cylinders for **both** bodies. Use identical abstractions and identical β heads for all proper faces. Choose one projection head. On the instantiated side declare the occurrences from $w$ and $e$ literally as written. The following scoping checks are essential.

1. Every binder occurrence in the pure expansion of $(w *_0 e)*_0 y$ comes from the parameters, including occurrences in its boundary tuple. The new data $Y,y$ are variables. Thus the declarations for the instantiated side can reproduce $w$ with all its internal closed choices. For a binder with ordinary arguments, declare the head and proceed recursively through the arguments. Even an occurrence whose closed index uses a large parameter context is available with its actual parameter arguments over $P$.
2. In a lower β on a face the model is bound in that head's own index. Its external model arguments remain ordinary slots. Choose these heads in increasing face dimension, declaring the already chosen lower data. They can be named over $P$ in the next output. In a representation requiring a typed exemplar with ordinary arguments one may use $\sigma$ for the exemplar and retain only the head with its parameters.
3. The declaration of $h$ on the $N$ side is accepted by $Ud_R=Ud_N$. It has the correct literal lower faces by the common choices. The body in the index on that side is still $d_N$.

In particular the generic variable in this construction never occurs free in a reclosed index taken from $w$. This is exactly where the nested β example in the companion differs.

Write the two top cylinders as

$$
 B_R:P(h)\longrightarrow L(d_R[\sigma]),\qquad
 B_N:P(h)\longrightarrow L(d_N[\sigma]).
$$

Here $P(h)$ is the minus composite, starting from $h$ and whiskering by the projection and the β cells at the target faces. It is literally the same term twice. The plus composite $L(z)$ starts at $z$ and successively prewhiskers at cuts $1,\ldots,k-1$ by the β cells at the source faces. This is the globular cylinder recursion, with the weight fixed. For instance at $k=2$ the common side is $(h\mathbin{\triangleright}\pi_\sigma)*\beta_b$, and the other sides are $\beta_a*d_w[\sigma]$ for the common faces $a,b$. At $k=1$ there are no plus whiskers.

Compose $B_R^-$ with $B_N$. Now cancel the common plus whiskers **from the outside in** by §1. At each stage the two inputs are parallel since the lower bodies were identical. This gives

$$
 (R *_0 e)*_0 1_{B^0}\ \sim\ (N *_0 e)*_0 1_{B^0}.
$$

Apply identity padding and cancel $e$ on the right. The resulting marked $(k+1)$-cell is $J_k(R,N)$. This construction requires η only on maps, and uses $\beta_k$ even for a target which is itself a ∀. At objects §2 gives the equivalence version. Applying DES recursively to the marked comparisons and their marked laws yields inverse data to every finite depth, with earlier choices retained. This proves coherent invertibility in the sense of the stipulated inverse tower.

## 4. Different repairs of the same derivation

The mark does not assert uniqueness of a comparison. We give two repairs built from binder rules, with no additional variable or arbitrary loop. Use the open context $(A:\star)$, telescope $S=(X,x:A\to X)$ and inner telescope $U_X=(Y,y:X\to Y)$. Write

$$
 c=\Lambda_{U_X}(x\,{;}\,y)\,{;}\,\pi^{U_X}_{(X,1_X)} .
$$

Take the map β for $c$ at $(A,1_A)$ and compose it with the identity on its open target. In the closed derivation take the β with parameters $(A)$, and the identity on the canonical representative $N$ of $c[A,1_A]$. The forced target $R$ and $N$ are both $A\to A$. Write them as $g_1\,{;}\,p_1$ and $g_2\,{;}\,p_2$. The intermediate ∀ objects $T_1,T_2$ have parameter lists $(A,A)$ and $(A)$. Both have the same instantiated entry types. The two $g_i$ erase to the abstraction with body $1_A\,{;}\,y$.

One comparison $j:R\Rightarrow N$ is the variable-target recipe of the companion, using the two β's on $R\,{;}\,y$ and $N\,{;}\,y$, with one common abstraction and unitors.

For the second comparison use $p_i(v)$ for the two projection heads at a general model $v=(Y,y)$ and put $\phi=\Lambda_{T_2}(p_1({\rm gen}))$. Its β gives $\phi\,{;}\,p_2(v)\Rightarrow p_1(v)$. Over the generic model paste

$$
 (g_1\,{;}\,\phi)\,{;}\,p_2(v)
 \xRightarrow{\rm assoc} g_1\,{;}\,(\phi\,{;}\,p_2(v))
 \xRightarrow{g_1\triangleleft\beta_\phi}g_1\,{;}\,p_1(v)
 \xRightarrow{\beta_{g_1}}1_A\,{;}\,y .
$$

Call this paste $\alpha$. The heads $g_i,\phi$ and both projection heads with their parameters are available over $(A)$. In particular $\beta_{g_1}$ can have the displayed composite face by declaration. Form
$\theta=\eta^-_{g_1\,{;}\,\phi}*\Lambda_{T_2}\alpha$, declaring the last face to be $g_2$. Its type is $g_1\,{;}\,\phi\Rightarrow g_2$. At $v=(A,1_A)$ use

$$
 \kappa=(g_1\triangleleft\beta_\phi^-)*{\rm assoc}^{-}*
             (\theta\mathbin{\triangleright}p_2):R\Rightarrow N .
$$

The body of the Λ cell is marked, so this is also an invertible comparison by the mark rules in the question. Both choices admit a fixed reverse with the same heads for the law repairs. Both insert a single comparison at the same interface. In particular this test does not vary the representatives of the exterior boundary.

### A separating interpretation

Use a strict higher category with one object and one arrow. Its 2-endomorphisms are the integers under addition at both cuts, with only identity higher cells. Commutativity gives interchange. Equivalently the following is a grading on **erased** terms. A 3-cell must have equal grades on its faces.

| Operation in dimension two | Grade |
|---|---|
| Pure CaTT pasting | Sum under strict pasting, structural cells zero |
| Map β and its reverse | $0$ |
| Map η and its reverse, in the direction of the question | $+1$ and $-1$ |
| Λ on a 2-cell | Grade of its body |
| Cone and reverse, if included | $0$ |
| DES inverse of a 2-cell | Negative of its grade |
| DES laws on 1-cells | $0$ |

Here are the soundness checks. A context valuation assigns integers to 2-variables subject to equality on the two boundaries of each 3-variable. Higher values are forced when the boundaries agree. All model slots have dimension zero or one, so the valuation extends uniquely across a bound telescope. This makes the Λ clause substitution-stable, in particular the grade of a 2-cell body equals that of its instance at every model.

For an explicit check of the pure rules, work on a **generic pasting context** with such a valuation. Give each generating arrow a temporary integer potential so that every generating 2-cell has grade equal to target potential minus source potential. This is possible by pasting-context extension. A new arrow to a fresh object starts with potential zero. A new 2-cell to a fresh parallel arrow determines that arrow's potential. A new 3-cell to a fresh parallel 2-cell forces that 2-cell to have the same grade. Later higher extensions impose no further condition. Extend potentials to pure maps by path sums, with identities of potential zero. A pure map head has a string or a point as arity and takes its total path by support.

Interpret a pure 2-head by the difference of the potentials of its target and source in its own arity. This is independent of choices. Indeed any change of potentials is constant on the parallel arrows over each consecutive pair of objects, since each new parallel arrow is joined to an existing one by a 2-cell. The change on a path depends only on its ends. The difference formula now holds for **every** pure 2-term on a pasting diagram by substitution induction. Pull the potentials back to the maps supplied for a head's arrows. They realize the supplied grades by induction on its 2-arguments, so they compute the same difference for the head. In particular the formula adds grades under either composition and gives zero for associators and unitors. Any two parallel pure 2-faces of a 3-head therefore have equal grades. Once checked on its arity a pure head can be applied to arbitrary typed arguments, without choosing potentials on the ambient context.

For $\beta_2$ the two grades are $|\alpha|+0$ and $0+|\alpha|$. For η on a 2-cell they are $|\gamma|+1$ and $1+|\gamma|$. Both directions therefore exist. Each law on a 2-cell cancels opposite grades. Each DES law does the same, including for a composite. All higher operations have parallel boundaries of dimension at least three and those values are unique. Marks are sound because the whole interpretation is invertible. This checks the full displayed signature. In particular the grading does not distinguish parameter lengths, so arbitrary mixed declarations are harmless. Alternatively apply it directly after erasing a putative closed comparison.

Now $|j|=0$. All constituents of $\alpha$ have grade zero. The reverse η in $\theta$ contributes $-1$, giving $|\theta|=|\kappa|=-1$. The common exterior β and identity both have grade zero. Thus the two repaired derivations have unequal grades and **there is no 3-cell in either direction**, even openly. Also the erased $\kappa$ cannot be related to an identity. No triangle or other compatibility law equating these choices is among the specified generators.

This answers the quantifier over admissible choices in Q2. If two outputs are parallel with literally equal erasure, §3 already compares them. Here the distinct inserted pastings give different erasures, as allowed by Q1. Requiring a specified nullhomotopy of each erased comparison would impose an extra admissibility condition.
