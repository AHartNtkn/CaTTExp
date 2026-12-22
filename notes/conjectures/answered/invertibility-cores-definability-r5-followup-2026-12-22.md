# Round five follow-up. The remaining finite comparisons

**Status.** This narrows the low-cut soundness problem to two maps of finite terms. The maps are displayed below. Their required properties in an arbitrary interpretation are still open. The argument also addresses the endpoint hypothesis for the 2-core. It gives no general high-core term or negative model.

## What can now be removed

The earlier completion argument used a small dense category of probes and closure of the passing test under all filtered colimits. Both can be avoided. There is a term $t:T\to Y$ that passes, built by one graded initial algebra and one pseudo coequaliser. What is still needed is to make the stagewise contractions and boundary operations available **after** the coequaliser. In particular merely producing a sound term whose individual globes cover the required cells would not finish the proof.

Here is the order of the arguments, including their scope.

1. **Endpoint detection from the walking square** proves a lax-cell lemma by induction in fixed homs. The two endpoints and the top mixed atom suffice to test invertibility. For pseudo arrows the mixed test is automatic. This removes hypothesis (E) from the 2-core calculation under the indicated square convention.
2. **Testing low cuts without higher transport in a classifier** replaces (T). The lift adjoint applied to a hom of the pseudo comma moves a cell over a fixed arrow to a vertical cell one dimension higher. This allows induction using just the outgoing lax comma and its successive homs. The computation of the comma criterion and whiskering is given separately from the induction.
3. **The boundary test propagates through all finite cuts** removes the tensor-generation clause of (B). Restrict the graph transition along the test globe. Even when its projection to the parameter does not collapse, the input and the transposed base diagram can collapse simultaneously. This proves closure at a lax cylinder from the preceding cut and permits induction using the suspension quotient.
4. **Internalising the sequence** gives the finite term and the reductions below. It builds the natural-number grading inside the language. The change-of-index calculation uses decidability of equality on the index and the groupoid product comparison. Passing is proved by induction with the relative map test, before forgetting the grading.
5. **Synchronising two internal sequences** removes the common grade by splitting a grid into two triangles. It reduces the first comparison to two ordinary base changes of a single coequaliser. At cut one two more base changes of that same coequaliser suffice for the second comparison.
6. **Replacing the dense presentation by a single sequence** is an independent, external version of the completion step. It also gives a compact-test criterion that only uses mapping out of the test objects and their tensors with one boundary shape.

The finite shape inputs are the walking lax square with its principal atom, the commuting square and interval connections, and composition of the edges in those diagrams. The hom calculations use the ordinary Gray interpretation of those finite shapes, as in the endpoint note. The argument uses fullness at specified endpoints over arbitrary parameters when lifting a lax diagram through a full restriction. If the phrase “full sub-object” means only the stated point membership rule and not fullness on such homs, retain that property explicitly. Likewise abstract biclosedness by itself has not been used as a proof of the walking square presentation. These distinctions matter for applying the reductions to a minimal axiomatisation.

## The two maps

At cut $d$ let $V$ be the fixed admissible part of $[D^d,Y]$. Use the graded sort $X\to N\times Y$, with shift $i$, of the internal note. Write $Q_i X$ for the pseudo coequaliser of the identity and $i$ over $Y$, so $T=Q_i X$. Take the two maps
$$
 Q_k(X\times_{N\times Y}X)\longrightarrow T\times_Y T,
$$
$$
 Q_b\big([\partial D^d,X]\times_{[\partial D^d,N\times Y]}(N\times V)\big)
  \longrightarrow [\partial D^d,T]\times_{[\partial D^d,Y]}V .
$$
Here $k,b$ apply the shift to the sort entries, advancing the common grade. The coequalisers forget the grading. The diagonal into the first source from $T$ is an equivalence by the split-pair lemma. Hence the first comparison is an equivalence exactly when $t$ is monic. Once this holds, the second comparison already lifts through the mono asking for a $D^d$-cell of $T$ over the given boundary diagram. It suffices that it detect that mono. Equivalences for both comparisons suffice, as verified for example under the sequential exactness criterion of §7 of the internal note. At cut one the second map has only binary products and pullbacks in its arity.

No global small-colimit or filtered-closure requirement remains in this formulation. Neither comparison is an instance of unrestricted base change in round five. For example the first involves pullback over $Y$ where $X\to Y$ has not been shown to be a cocartesian fibration. Using the gluing lemma on the candidate mono before proving the relevant comma conditions would assume the missing step.

## Verification

The proofs are arguments by universal properties. The Python check treats the split-pair lemma on one-object groupoids for the sign quotient of the symmetric group on three letters. It checks all hom-sets of the two homotopy equalisers in 72 cases, including 24 where the endomorphism moves the chosen section. It also checks the two segment formulas and the outgoing comma calculation for the ordered maximum monoids on two through eight elements. The counts are 203 universal arrows, 336 other arrows, and 1,715 hom lifts. For the grid lemma it enumerates all 4,096 binary edge labellings on a three by three grid. Each choice of the four square differences and two diagonal paths has exactly one free orbit of extensions under changes at the six off-diagonal vertices. These checks concern the auxiliary calculations only. The two finite comparisons above have not been verified in general.
