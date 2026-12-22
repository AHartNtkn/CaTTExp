# Closed binder comparisons fail at β

The answer depends on which dimensions the binder rules act in. I use exactly the list in **Closing binders in a CaTT-style theory**, with the following results.

| Question | Result |
|---|---|
| Q1 | **No.** Even with literally identical boundaries, two presentations of a β need not admit the comparison 3-cell. |
| Q2 | **Yes** for insertion at the actual meetings in a derivation. The companion **Translating open derivations by repairing the output of β** proves this in all dimensions. Only parallel 1-cell comparisons are needed. |
| Q3 | **No.** Even granting the two inverse laws for each pair, the displayed κ has no inverse up to a 3-cell, even after erasure. |
| Q4 | The β clause fails already in this fragment. The other low-dimensional constructions are given below. The Q2 proof includes the restricted case. |

Here β and η have the displayed **2-cell** types, in both directions. Only Λ is given on bodies of every dimension. In particular a 2-cell body $d:c\Rightarrow c'$ gives $\Lambda_2 d:\Lambda c\Rightarrow\Lambda c'$. No rule in the list gives a 3-cell relating $(\Lambda_2 d\mathbin{\triangleright}\pi)*\beta_{c'}$ to $\beta_c*d$. Such a rule would change the problem. Likewise, no action of π on model morphisms is assumed. I use the direction $f\Rightarrow\Lambda(f\,{;}\,\pi)$ for η and write $*$ in execution order.

## 1. Two counts on 2-cells

Work in a context with only object variables. Count **exposed** operations in dimension two. A binder head is atomic, including when its index or arguments contain other operations.

* $L$ assigns 1 to every $\Lambda_2$ head, and 0 to all other generating 2-cells.
* $B_r$ assigns 1 to each forward β whose parameter context has length $r$, and 0 to all other generating 2-cells.

Extend each count by strict pasting. Both horizontal and vertical composition add, identities and structural 2-cells have value zero, and whiskering preserves the value. For every derivable $D:p\Rrightarrow q$ the following hold.

$$
 L(p)=L(q), \qquad B_r(p)\geq B_r(q).
$$

Without the Q3 law heads the second relation is also equality.

**Justification for arbitrary CaTT heads.** Here are details of the strict interpretation used in this argument. A pure CaTT operation of dimension $n$ realizes the total strict composite of its pasting diagram, padded with identities up to $n$. In particular the arity has dimension at most $n$. Recall why this works.

1. A globular pasting diagram is a string of suspensions of smaller diagrams, with a point as the empty string. Its free strict category has, between distinct objects $i<j$, the product of the free strict categories of the successive smaller diagrams from $i$ to $j$ as hom. Composition concatenates tuples. Endomorphism homs are terminal and backward homs empty. This follows by the free property, since a map out is specified on adjacent homs and the objects. Thus a strict cell using the whole diagram, including faces in its support, is unique in any specified dimension where it exists. It must traverse the whole string and be full in each factor. Induction gives the dimension bound and identifies it with the total composite. Its faces are the composites of the corresponding boundaries, or the same composite one dimension lower in the identity case.
2. Induct on pure terms. In the composition rule the specified faces are full on the two boundary diagrams. In the coherence rule they are full on the entire diagram. The preceding description therefore gives precisely the required faces. Under substitution the total composite uses the union of the supports of its labels, including their faces. Indeed pasting a labelled string concatenates paths, with the same assertion recursively in the homs, and gluing along a face retains that face in the support. This proves the support assertion used in the induction and gives substitution by evaluation of the labels. For the identification of CaTT pasting contexts and their boundaries with trees see Benjamin–Markakis–Sarti, Theorem 5.5, <https://arxiv.org/pdf/2405.00398>. The two support rules are also in §2 of <https://arxiv.org/pdf/2501.11620>.

For the counts one can therefore use a strict category with one object, one 1-cell, natural numbers as 2-cells under addition at both cuts, and a unique 3-cell $i\to j$ just when $i=j$ for $L$, or $i\ge j$ for $B_r$. Addition is commutative and monotone, so interchange and the lower-cut compositions of 3-cells hold. Use only identities above degree three. Equivalently, evaluate just the terms through degree three in the fixed ambient context. No semantics for a universe of models or for open substitution under Λ is required. The dimension bound keeps higher arguments out of a pure head of degree at most three.

The only binder check in degree three in Q1 is $\Lambda_3$. Both faces have head $\Lambda_2$, even with declarations, hence the same value. The Q3 laws go from a pair to an identity. Both sides have $L=0$, and $B_r$ can only decrease. This last argument even allows the two displayed factors of a law to have distinct parameter lengths. The checks concern the **instantiated** heads. Their closed indices survive substitution. In particular a cell buried in an index is never counted a second time.

## 2. A β family with fixed faces

In $\Gamma=(A:\star)$ take

$$
 \Delta=(X:\star,x:A\to X),\qquad T=\forall\Delta.X,\qquad
 g=\Lambda_T(x),\qquad p=\pi^T_{(A,1_A)}.
$$

Fix the written $T,g,p$ over $(A)$ once. For every $r\ge1$ take $P_r=(A,Z_2,\ldots,Z_r)$ of objects, use the same telescope, weight $A$, and body $x$, and declare the occurrences on the composite face to be the fixed $g$ and the fixed projection head, weakened from $(A)$, with their common $T$. Over $P_r$ the generic face is $g\,{;}\,\pi^T_{(X,x)}$ and the other face is $x$. All declarations agree on erasure already there. Only the argument slot of the projection receives the generic model. Equivalently form the head over the larger scope and then substitute $A$ for each extra object. At the given model this yields

$$
 b_r:g\,{;}\,p\Rightarrow 1_A.
$$

All erase to exactly the same β. The telescope is binder-free. The terms differ at the **outer** head, where $B_r(b_s)=[r=s]$.

With identity comparisons on unchanged faces, $b_1$ to $b_2$ would require $0\ge1$ for $B_2$. More generally, fix **any** comparisons on the common lower cells. They are finite terms, independent of which $b_s$ is about to be compared. Choose $r>1$ absent from those counts. In the square of squares from $b_1$ to $b_r$, one pasted face contains $b_1$ and the other $b_r$, each once, whiskered and pasted with the fixed lower data and structural cells. Thus the same contradiction holds. If the opposite convention for cylinders is used, exchange the inputs. Choosing new lower loops separately for each pair of top cells would abandon congruence on the boundaries.

This proves Q1 false, also with the directed laws of Q3. It refutes precisely the β clause requested in Q4. The counterexample does not depend on a failure to construct a cylinder for a pure coherence.

## 3. The particular κ

In the notation of the question, $L(\theta)=1$ since θ contains one exposed $\Lambda_2(\alpha)$. Its other factor is η or its reverse. The whiskered reverse β and associator in κ have value zero. Thus

$$
 L(\kappa)=1,\qquad L(\kappa*d)=1+L(d)>0=L(1)
$$

for **any** candidate reverse $d$. This rules out even one cancellation 3-cell in either direction. The same argument applies to $d*\kappa$. It works after the indicated generic substitution and in the open calculus after erasure, since $L$ ignores all closure information. It even survives adding reverse 3-cells for the stated inverse laws. In particular typability of a reverse composite does not establish its inverse laws. A rule for β on 2-cell bodies would break this count, as would a comparison identifying $\Lambda_2(1)$ with an identity.

There is also a distinction at objects. If “equivalence” requires recursively invertible witnesses, even distinct object closures in $(A)$ cannot be equivalent under just the stated rules. To see this, count **all** exposed binder 2-heads with weight one. Across a 3-cell this number can only decrease, by the same argument as in §1. An invertible 3-cell must preserve it, since its reverse exists. Thus any 2-cell with an inverse and invertible cancellation witnesses has count zero. Such a 2-cell preserves the length of the underlying strict 1-path, counting each π and $\Lambda_1$ as one edge. Indeed its strict pasting contains only identities at dimension two, so its two paths agree. In $(A)$ there are no generating 1-variables and a path of length zero stays at the same syntactic object. A composite through a different object therefore cannot have an invertible comparison to an identity. The next section gives the two-way cells in the weaker sense used in the examples.

## 4. What can be built through dimension one

Use the declaration rule literally. A closed occurrence in the current parameter scope may be named in an output if its erasure agrees there. This includes occurrences with arguments. In a pure composite, declare each occurrence in its arguments, consistently at repeated endpoints. For an occurrence entirely over the parameter scope this works by recursion on the pure skeleton, stopping at each declared binder head and supplying its own arguments. No declaration here needs to capture a variable of a future model.

### A parallel comparison

Let $u,v:D\to B$ have the same erasure and **literally** the same endpoints. The following gives $J(u,v):u\Rightarrow v$. Use the whole current context as parameters.

* If $B$ is a variable, take $H=\forall(Y:\star,y:B\to Y).Y$ and body $u\,{;}\,y$. Fix $h=\Lambda_H(u\,{;}\,y)$ and $p=\pi^H_{(B,1_B)}$. Use two β instances with the same left face $h\,{;}\,p$. Their right faces are $u\,{;}\,1_B$ and $v\,{;}\,1_B$. For the second use body $v\,{;}\,y$ and declare the occurrence of Λ to be $h$. This passes **before** instantiation because $u,v$ erase equally. Declare the occurrences of $u$ or $v$ in the respective right faces over the parameters. The only model-dependent part there is $y$. Write the result in order as
  $$
   u \xRightarrow{\rho_u^{-1}} u\,{;}\,1_B
     \xRightarrow{\beta_u^-} h\,{;}\,p
     \xRightarrow{\beta_v} v\,{;}\,1_B
     \xRightarrow{\rho_v} v .
  $$
  Here $\rho$ is the right unitor. This also works whenever $B$ is its chosen canonical closure, so that the identity is accepted in the model slot.
* If $B$ is a closed ∀, write its erased telescope once over the parameters with canonically closed entry sources. Use a projection on this telescope declaring source $B$. Form $h=\Lambda_B(u\,{;}\,\pi_{\rm gen})$. Take η at $u$ and reverse η at $v$, both declaring this same $h$ on the abstracted face. Their composite is $J(u,v)$. Again the entire declaration of $h$ is over the parameters. The generic model is internal to its index.

These exhaust objects. One can take the identity for identical inputs. No higher action of Λ is used. In particular the first construction can itself repair the example of the question in place of κ.

### Objects, including nested telescopes

For two presentations $T_1,T_2$ of one ∀ choose a single written telescope $\Delta^0$ by closing the common open entry sources over the current scope. This is possible recursively because they are objects, hence variables or smaller ∀ expressions. Define $p_i$ over its generic model by the π head with **this** model telescope and declared source $T_i$. The declaration checks over the parameter context because the erased ∀ is the same. Put

$$
 E_{ij}=\Lambda_{T_j}(1_{T_i}\,{;}\,p_i):T_i\to T_j .
$$

All four erase identically. There are cells $1_{T_i}\rightleftarrows E_{ii}$ by η and its reverse, declaring $E_{ii}$. Compare $E_{ij}\,{;}\,E_{ji}$ with $E_{ii}\,{;}\,E_{ii}$ by $J$ in either direction. Whisker the two η comparisons and use the unitor to reach $1_{T_i}$ or return from it. This gives both directions at both objects. Use the identity for a variable.

There is no implicit identification of the two original contexts of models. For example if their entries are $z_i:S_i\to X$ with unequal closures of the source, transporting a model from 1 to 2 keeps the sorts and replaces $z_1$ by $E_{21}\,{;}\,z_1$ for the **source** pair. Leave identical sources and arrows between sorts unchanged. This entrywise prescription gives a typed substitution since no arrow depends on an earlier arrow. The reverse uses $E_{12}$. Its round trip on each arrow is related to that arrow by associators, the two-way cells just constructed and a unitor. The resulting model generally has a different erasure. In the construction of $E$ we instead use fresh projection heads with a common arity, possible precisely because the **output** source of π can be declared. Applying either original projection directly to the other generic model would be invalid. This argument also explains why no cone rule is implicit in the construction.

### Λ, π and pure coherences

For $f_i:a_i\to b_i$ with equal erasure write $E^a,E^b$ for the families above, using identities throughout a variable family. There is a square from $f_1\,{;}\,E^b_{12}$ to $E^a_{12}\,{;}\,f_2$ as follows.

1. Insert $E^a_{11}$ on the left using a unitor and the endomorphism comparison.
2. Apply $J$ to the parallel pair
   $$
    E^a_{11}\,{;}\,(f_1\,{;}\,E^b_{12}),\qquad
    E^a_{12}\,{;}\,(f_2\,{;}\,E^b_{22}).
   $$
   The bracketings match on erasure.
3. Contract $E^b_{22}$ on the right and use the unitor.

For Λ take $f_i=\Lambda_{T_i}(c_i)$, with $a_i=W_i,b_i=T_i$. For π take $f_i=\pi^{T_i}_{\sigma_i}$, with $a_i=T_i,b_i=X_j[\sigma_i]$. This works also for differing model arguments. If the convention uses identities at equal objects, replace the associated external $E_{ii}$ by the unit using the same η cells. For equal endpoints one can use $J$ directly with unitors. These are existence formulas, with no claim of higher compatibility.

For a 1-dimensional pure head its arity is a point or a string of arrows. For a string $f_1,\ldots,f_k$ use the given edge squares in order from the last edge to the first, moving the vertex comparison from the far right to the far left. Whisker by the still unchanged first-copy prefix and the already changed second-copy suffix, with associators at each step. Use the pure coherence from the specified composite to the bracketed string at entry and the reverse coherence at exit. For a point the square is the two unitors at the vertex comparison. Equivalently this is dimension-one naturality. Variables can use the identity with unitors.

In general the needed pure operation is a **typed generic filler** over the cylinder of the arity for the upward-closed selection of changing variables. It must have the prescribed two restrictions and the recursively specified pasted boundary, including its bracketing. Supply one term at unchanged entries and both values and the matching comparison at every changed entry, in context order. They form a substitution exactly when the earlier components give the required boundary types syntactically. Ordinary substitution of this tuple into the pure filler suffices, regardless of binder heads in the components. No action on their indices is required. Invertibility would separately require inverse data or a preservation proof. Theorem 3.1 and Lemma 3.3 of Benjamin–Markakis–Offord–Sarti–Vicary, <https://arxiv.org/pdf/2501.11620>, have depth restrictions (at most one in the context and the relevant expression). They do not supply unrestricted depth by this argument. Even granting every pure filler leaves §2 unchanged.
