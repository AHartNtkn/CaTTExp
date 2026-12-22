# Wide conversion and the two substitution conventions

This note addresses Q1 of [the question](semistrict-surface-gray-kernel-r2.md). It uses the variable rule. The raw-parallel theorem and algorithm are in [the main analysis](semistrict-surface-gray-kernel-r2-analysis.md). I use “round 1” for [the Gray answer](https://github.com/AHartNtkn/CaTTExp/blob/83d38b4ff84e80ac4cb45333037aa60e3038f059/notes/conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md).

## 1. Which substitution is at issue?

With closure under **surface substitutions**, restricting the generating list (ii) to kernel tuples makes no difference. Use (ii) at the identity of the generic tree and substitute. In particular both no-unit counterexamples of round 1 hold in this interpretation. The distinction in Q1(a) is substantive for closure under **kernel substitutions**, as in the repository's [surface equality interface](../../../src/CaTTExp/Surface/Conservativity.agda). I take this latter convention for the rest of this note. Use congruence also in the type of a generic head.

There is a useful intermediate result. In either example of round 1, overlap §§1–5, it suffices that **one** of the two top route equalities $P_H\approx Q_H$, $P_K\approx Q_K$ hold, without any extra clause (ii) on the two tiles. Indeed the two edgewise identifications use only (i) on raw tuples. Thus all four routes then agree. On a generic pair of $n$-discs the tile with type $P\to Q$ is congruent to the head with type $P\to P$ by (i) on the tree. The latter compares both ways with $1_P$ by raw coherences on the same tree. Their applications at the tuple of rows are well typed. Since the four routes now agree, conversion identifies the types needed to use these comparisons on the original tiles. The edge comparisons use kernel (ii) and compare to identities as in round 1. The rest of the separation and weak-equivalence return is unchanged. Thus even extending **only (i)** to surface tuples suffices for both failures.

The last argument needs the route equality. Congruence of two applications formed from equivalent generic types does not itself imply equivalence of their substituted types under kernel-only closure.

## 2. A bound using the whole set of cuts

Let $J$ consist of the positive exchange cuts, $I_0$ absent. Call a set of laws **available** if it belongs to any of these conservative regions of round 1, including their subsets.

* $A,U$ without exchange.
* $A$ with at most one exchange and without units.
* At most two exchanges without $A,U$.
* In the immediate reading, exchanges alone with no $a<b<c=b+1$ in the set.

In dimension $h$ it suffices that the laws left after retaining only $j\le h-4$ from $J$ be available. This works with either tuple convention. In particular with $A$ and no $U$ the second exchange $c$ can first cause failure in dimension $c+4$. Without $A,U$ even all-cuts exchange is conservative through **the third cut plus three**. In the immediate reading one can replace the third cut by the smallest top of a forbidden triple, taking infinity if none exists. These bounds are sharp for the corresponding round 1 surface failures when the first obstruction has that top.

To prove this use the rank truncation of round 1, A,U §8, with the *retained* rank theory in place of the A,U theory. For $h\ge4$ put $m=h-1$. Through rank $m-1$ a discarded exchange cannot act. Its first possible rank is $j+2\ge m$. Restricting a higher equation to a face either gives the same exchange on still moving arguments or equal faces at and below the execution cut. The retained theory has prescribed-boundary lifting on globular arities and return, by the corresponding positive part of round 1. Use its free algebra through the imposed ranks, with raw higher operations and the generic head convention of that proof.

At $m$ pass to mutual reachability at fixed boundary, at $m+1$ take the reachability preorder, above it the unique fillers. A top slot is monotone by thickening it in the one active column. Equations in rank $m$ have parallel representatives by the lower-face check and give mutual reachability by the arity lifting. On a rank $m+1$ generic head choose representatives on the $m$-slots. Comparability at the exact endpoints follows by pre- and postcomposition, so the head descends to the preorder. This gives the raw map at the original query, hence a witness before truncation and then raw return. This proof uses nothing about the particular retained equations beyond the lower-face test, arity lifting and return. For $h\le3$ use the strict-image bound. The diagonal braid with $U$ still works for kernel tuples, as detailed in the [independent check](../../reviews/semistrict-surface-answers-2026-12-22.md) §1.

## 3. Why the two routes do not become equal under kernel closure

Here is a more stringent test than checking the displayed tuple of the tile. In the two contexts of round 1, overlap §1, **$P_H\not\approx Q_H$ under kernel closure and kernel (ii)** for the indicated minimal sets. This concerns definitional equality. It makes no assertion that the raw separating type is uninhabited in the surface.

Write $d=c+1$, $n=d+1$. Suppress all nonmaximal arguments of a binary constructor and retain its cut, input ranks and ordered operands. An $X$-edge has outer cut $c$, one moving row of rank $n$ and a stationary row of rank $d$. The $Y$-edge has the same description. Here is the invariant on the moving rows, displaying their full top structure up to the indicated variable leaves.

| Case | Moving $X$ row | Moving $Y$ row |
|---|---|---|
| Associative | $X *_a v^\pm$ | $u^\pm *_a Y$ |
| Triple | $X *_b R_+(v^\pm)$ | $Y *_b L_+(u^\pm)$ |

Use the definitions in overlap §1, so $L_e(z)=z *_a v_b^e$ and $R_e(w)=u_b^e *_a w$. Either order of the two rows inside an edge is allowed. An entire route has outer cut $d$ and its two edge children in their original **temporal** order.

The following details justify inspecting syntax in this test.

1. At the outermost constructor, a step of the generated relation is either congruence or a generating equation on a kernel tuple, in either direction. This follows by flattening transitivity and pushing kernel substitutions through the proof. They preserve congruence and compose on kernel instances. In particular a step with a word instance at the root starts or ends at a raw term there. In the no-unit laws neither a variable nor an identity can have a product at the other end. A binary product head cannot be turned into a collapsed head by changing its generic type. On its two independent discs its strict tag is a nonidentity using both slots, and the generic types in the equality have the same strict faces. In these profiles the two moving positions give distinct outer faces. Congruence in the tuple preserves maximal slot numbers. An inverse use of (ii) needs an identity at the root. These tests apply to the individual variable leaves too.
2. On product expressions one may overestimate (i) by allowing associativity where present and all typed flips, including all lower face instances, after inserting the actual arguments. To see the shape consequence even for an equality through converted intermediates, compute in the free word theory with all these flips as in round 1, exchange §1. Root cut is invariant. At a cut with associativity flatten its consecutive list. An exchange acts on two adjacent entries, both with the same smaller product cut, retaining the moving inputs and replacing stationary partners by the indicated faces. Without associativity it acts on the two children only. Identity and variable roots are inert. This description is valid already on the generic tree. When an input is a substituted word one may expose it as well. Otherwise keep it atomic, with its given faces when a flip calls for them.
3. At the $c$-root of an edge the only possible flip uses $a$ in the associative case, $b$ in the triple case. In the first case the moving $a$-list has length two, with $X$ or $Y$ atomic, so the split is forced. The stationary $d$-row is a three-letter $a$-list with just one $d$-letter, the other two of rank $c$ (one is $g$). The partner of $X$ is $v_l$ and the partner of $Y$ is $u_i$, since the complementary $c$-part is the two-letter face of $X$ or $Y$. Thus a flip still has the displayed shape. In the triple case the moving $b$-row admits no flip at $b$ since its first child is a variable. The stationary row has the two presentations $L_-(z)*_b R_+(w)$ and $R_-(w)*_b L_+(z)$, with one $d$-letter and one $c$-letter among $z,w$. The placement of the high input forces the required presentation. The $a$-products themselves have unique splittings. This proves the stated edge invariant under all interior steps. It also checks a word step at the edge root, where a generic equation might perform several flips at once. In particular the two $c$-entries cannot split further at $c$.

Now suppose **a raw term** had this route shape. At the common $d$-corner the two $c$-products must agree literally. If the moving rows of the two edges are in the same $c$-position, their restricted rows must agree. In the associative case their $a$-trees have the $d$-letter on different sides, and in the triple case the first $a$-product has its $d$-letter on different sides. So the moving positions are opposite. The corner must then be the two actual restricted moving rows, one from each edge. Its own $c$-seam would have to be literal. For the associative case this requires
$$
          (u^\epsilon *_a g)*_a v^\eta
           = u^\epsilon *_a (g *_a v^\eta)
$$
as syntax, impossible in either order. In the triple case it requires the $b$-products beginning with $L_-(u^\epsilon)$ and $R_-(v^\eta)$ to coincide. Their first $a$-products have rank patterns $(c,b)$ and $(b,c)$. Again this is impossible. The argument uses the written attaching maps of $X,Y$ and raw typing, even if irrelevant lower tuple entries were changed by congruence.

Thus **no first change of temporal order is possible**. Prior to it the invariant holds by congruence on the two edges. A root word step would require a raw representative with this shape, and a root (ii) step cannot apply. This proves the claimed separation. Similarly neither tile tuple can become kernel-typed simply by changing representatives of the two moving rows. Consequently a proof under the kernel convention must do more than apply the generic endo comparison of §1 to this square.


## 4. What changes with a gap

For the all-cuts convention **every** set containing $a<b<c=b+1$ still fails with surface (ii), by inclusion. A tempting extension to arbitrary $a<b<c$ keeps the same two columns and the same $X,Y$ as in overlap §1. The matching calculation does extend. At $b$ use
$$
 L_-(z)*_b R_+(w)=R_-(w)*_b L_+(z)
$$
for the required faces. When $|z|=|w|=c>b+1$ the displayed equality follows even if the all-cuts addition is only for unequal ranks. Apply the unequal rule to $1_z,w$ at $b$ and take the $c$-source in the globular algebra. Its two sides are literally the displayed words. No unit equation is needed. The edge comparisons at $c$ and the two top tiles still exist.

But for **each** $b<l<c$ the following factors in the ordinary strict label algebra are composable at $l$:
$$
       X *_b R_+(s_l v),\qquad Y *_b L_+(t_l u).
$$
Indeed the target of the first and source of the second are exactly the two displayed orders for $z=t_l u$, $w=s_l v$. In particular the obstruction is already visible at $l=b+1$ by immediate equal-height exchange. This calculation strengthens the observation in the [first review](../../reviews/semistrict-surface-answers-2026-12-22.md) §3.

There is a direct contradiction to the proposed integer correction on this example. Call the two $l$-composable labels $x,y$. On the generic pair of $n$-discs glued at $l$, take the $c$-composable rows $x*_l s_c y$ and $t_c x *_l y$ (first write them on the formal variables). Apply the $I_c$ tile, with the rows changing in opposite temporal orders on its two faces. Evaluating the tile as an application places the two changes in distinct tracks separated at $c$ in that tile. It gives correction one. Evaluating instead the single comparison head on the original $l$-pair with those very two route expressions for faces places the changes in tracks separated at $l$. It gives correction zero. Neither computation has an input integer. Both terms use the whole generic $l$-pair and have the same identity value there. A raw head one rank up therefore compares them. The proposed interpretation, locally discrete above the integers, cannot interpret this head. This rules out that model even without having to find a filler for the original two-order query.

## 5. Status

| Wide family, positive cuts only | Surface (ii) | Kernel (ii) with kernel substitution |
|---|---|---|
| $U$ present | Conservative exactly when $J$ is empty | Same |
| $A$ present, no $U$ | Conservative exactly when $\lvert J\rvert\le1$ | Positive for $\lvert J\rvert\le1$, unresolved here for more |
| Neither, immediate | Conservative exactly when there is no $a<b<c=b+1$ in $J$ | Positive without such a triple, unresolved here with one |
| Neither, all cuts | Positive for $\lvert J\rvert\le2$, negative with such a triple, other sets unresolved here | Positive for $\lvert J\rvert\le2$, larger sets unresolved here |

The positive entries use round 1 and inclusion. Adding $I_0$ fails in either reading by the directed square. Section 3 blocks a particular derivation of the kernel failures. Section 4 blocks a particular separation argument for spaced triples. Neither block proves the converse classification. The [finite checks](semistrict-surface-gray-kernel-r2-check.py) build the attaching maps, try both orders in both ranks for all four signs, and check the two intermediate faces against their explicit formulas at $l=b+1$.
