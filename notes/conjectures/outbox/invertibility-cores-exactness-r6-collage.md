# Collages over the interval in the coinductive ambient

**Answer to the ambient part of (COLL).** Yes, in every dimension, with preservation in both variables through the entire hom tower as in the question. This is a statement about spaces of maps. The passage from enriched bimodules to the particular lax arrow objects in the question needs proof. Below, free bimodules give a way to do this without identifying arbitrary lax transformations with strong transformations.

## 1. The two mapping problems

Write $L=Z_0$, $R=Z_1$ and fix $f:L\to A_0$, $g:R\to A_1$. Work in the coinductive ambient $\mathcal V$ enriched in itself with cartesian product. Use its completed enriched presentation, as in §§3–4 of <https://arxiv.org/abs/2610.38949>, the enriched category formalism of Gepner–Haugseng <https://arxiv.org/abs/1312.3178> and the bimodule formalism of Haugseng <https://arxiv.org/abs/1506.07341>. For the interval classification see also Gepner–Heine, *Colimits in Oriented Category Theory*, Theorem 4.1.6, <https://arxiv.org/abs/2608.02592>. The elementary two-colour description is also in *Cosieve pushouts and exponentiability over the walking arrow*, §1, <https://github.com/AHartNtkn/CaTTExp/blob/f0aaac2876e7b69978be92aa602ce50bc81fadec/notes/conjectures/answered/oriented-descent-without-straightening-2026-12-22/response-cosieves.md>.

A category over $I$ with the two given fibres is determined in this presentation by the enriched bimodule
$$
                      M(l,r)=Z(l,r).
$$
Indeed the reverse homs are empty. In a string indexing a composition or its coherence, the colours can only increase. A nonconstant string has exactly one change. The operations on that string have a consecutive list of left inputs, a single module input and a consecutive list of right inputs. Contraction of contiguous substrings gives precisely the two module actions, units, associativity and their joint coherence. This decomposition works for families of operations and comparisons and has the inverse which assembles the two sorts of strings. No equivalence crosses the cut, so completeness imposes no further mixed condition. Consequently the homotopy fibre of the left mapping problem in (COLL) at $(f,g)$ is
$$
                      \operatorname{Map}_{L,R}(M,N),
          \qquad N(l,r)=A(fl,gr).                                     \tag{1}
$$

Write $H(M)$ for the crossing arrow object of the assembled category. Its fibre at $(l,r)$ is the **whole** object $M(l,r)$. Its source and target projections are respectively cartesian and cocartesian. The lift actions are precomposition and postcomposition. For instance a square from $p$ to $p'$ over $(a,b)$ has comparison $b p\Rightarrow p'a$. It is universal over the target when $a$ and the comparison are invertible, and dually for the source. Taking a hom gives the comma of the two whiskering functors into the crossing hom and reverses the roles. This describes the lifts at each height. Actions at the two ends commute including the interchange comparisons, by cartesian composition of homs. In particular a map of bimodules induces a map preserving both families of cells.

The crossing object for $N$ identifies with $(L\times R)\times_{A_0\times A_1} H_A$. One can check this first on the two lift structures by the same square calculation, then on fixed pairs, where the map is the identity of $A(fl,gr)$. Detection in each variable proves the assertion. Thus the fibre of the right mapping problem is
$$
                 \operatorname{Map}^{\rm both}_{/L\times R}
                              (H(M),H(N)).                            \tag{2}
$$
The superscript imposes the two preservation properties. It selects components of the mapping space over the base. In particular there is no extra independent choice of a family of interchange data on a map in (2).

## 2. The comparison for a free bimodule

Write $O=\operatorname{Core}(L)\times\operatorname{Core}(R)$, the groupoid of colours within the two ends. For a family $K\to O$ let $F K$ be its free bimodule. In expanded notation its value at $(l,r)$ is the homotopy sum
$$
          \int^{(x,y)\in O} L(l,x)\times K(x,y)\times R(y,r).
$$
Here only the groupoid identifications are imposed in the sum. Restriction at the two units gives the usual free mapping property, with extension by the two actions.

The crossing object for this free module is the double comma
$$
       D(K)=\{(l,k,r,\ a:l\to x(k),\ b:y(k)\to r)\}.
$$
Indeed there is a map to $H(FK)$ by applying both actions to the generators. It preserves both lift structures. The relative hom calculation for commas gives the same preservation at higher levels, since the actions just whisker the comparisons. At fixed poles this is the displayed sum, by computing a total over a groupoid. Two applications of detection give the equivalence. Here and below, after fixing a pole, its coordinate is held constant in the hom tower. For example with $r$ fixed the source projection remains cartesian. This follows directly by precomposition with the other leg fixed.

For clarity, the extension property on this double comma is
$$
 \operatorname{Map}^{\rm both}_{/L\times R}(D(K),H(N))
                \simeq \operatorname{Map}_{/O}(K,H(N)|_O).           \tag{3}
$$
First extend from $K$ by the free cartesian property over $L$, carrying the $R$ coordinate by the constant leg. One can impose this coordinate by taking the fibre of the free mapping comparison into the product fibration $L\times R\to L$. Next take the free cocartesian extension over $R$, similarly fixing the $L$ coordinate. The intermediate object is the one-sided comma and the final one is $D(K)$.

Here is the preservation check on the second extension. It takes the value at $(l,k,a)$ and postcomposes by $g b$ in $A$. The chosen lift of a source arrow changes $a$ by precomposition and keeps $k,b,r$ fixed. Its comparison after extension is a whiskered comparison of the first extension and the associativity comparison. At a further hom the source lift has invertible off-source component and invertible principal filler. Its $b$ component is invertible too, by projection to the off-source factor of the double comma. The new filler is obtained by whiskering the former filler and using the interchange of the two actions, with the change in $b$ invertible. This is the same calculation one hom lower in the crossing hom, so applies at all levels. Conversely the inclusion at $b=1$ preserves source lifts, as is seen by keeping the off-source data fixed. Thus taking the source-preserving components of the second free mapping comparison gives exactly (3). This check uses the lift classes in the question at every level. Testing only the ordinary arrows would not justify the iteration.

Under (3) the comparison from (1) on $FK$ is restriction to the generators on both sides. It is an equivalence, naturally for **all** maps of free bimodules, since it is the original crossing-object comparison.

## 3. Pass to all bimodules

Use the augmented free simplicial resolution $M_i=(FU)^{i+1}M$, where $U$ forgets to the family over $O$. Its underlying augmented family is split by the unit. Its realization is $M$. Equivalently, the free formula preserves realizations since the variable family occurs only once inside the products, and the action on the realized object is induced by the actions on the terms. The unit splitting gives the result on underlying families and those detect equivalences.

One needs the corresponding realization assertion for the **totals** of the crossing objects, including preservation by a map out. Here is a justification. In the ambient, for cocartesian fibrations over a fixed base and preserving maps, colimits are computed on total objects and commute with restriction to arbitrary base changes. This follows from straightening with pointwise colimits and the lax colimit formula for the total, or the total-space lemma in *The source variable by fibrewise localisation*, §3, <https://github.com/AHartNtkn/CaTTExp/blob/73fa6729b0fef933b56fdd6818f72a6014ffa8e7/notes/conjectures/outbox/truncation-from-homs-at-points-source-variable.md>. Use the dual result as well. For ambient straightening see Gepner–Heine <https://arxiv.org/abs/2608.02592>, Theorems 1.8.1–1.8.2.

For each $r$, realize $H(M_i)|_r$ in cartesian fibrations over $L$. Its preserving comparison to $H(M)|_r$ is an equivalence at each $l$ by the split family calculation. Thus it is an equivalence, including on totals. Now realize $H(M_i)$ over $R$ in cocartesian fibrations. By the first calculation the comparison is an equivalence on the fibres at each $r$, so again is an equivalence on totals. Interchanging the two variables also proves the realization assertion as cartesian fibrations over $L$. This argument avoids assuming that arbitrary pullback of an arbitrary realization commutes with realization.

Mapping the resulting total to $H(N)$ over $L\times R$ gives the limit of the mapping spaces. The cocartesian subspaces are also computed by this limit, by the realization over $R$ with the other coordinate fixed as a map to the product fibration. Likewise for the cartesian subspaces by the other realization. Their intersection is a pullback of unions of components. Hence (2) is the limit of the free calculations. So is (1). This proves the comparison on each homotopy fibre. Varying $f,g$ gives (COLL) on spaces, as asserted.

The enriched presentation and the free simplicial resolution are ambient inputs. In particular there is no deduction here that an arbitrary structure in the question admits a presentation by such bimodules.


## 4. Comparison with the parallel calculation

The ambient conclusion is also recorded in *Objects over an arrow, and equivalences tested at points*, §2, <https://github.com/AHartNtkn/CaTTExp/blob/e483dc9102f19a8a6f0ee4ac2ddf13a1f46fbf87/notes/collage-rule.md>. The realization check above uses one-sided straightening twice and intersects the two preservation conditions. It requires no separate straightening theorem in a slice for the category of bifibrations.

One can equally run the ambient calculation before coinductive completion and restrict the result. The complete objects form a full subcategory closed under limits. The interval is complete, and the lax arrow object into a complete object agrees with the ambient one, by compatibility of the Gray tensor with completion. Thus the fibres, crossing objects and their square and iterated hom tests for preservation agree. The mapping-space comparison restricts without having to realize the bar construction inside a smaller abstract structure.
