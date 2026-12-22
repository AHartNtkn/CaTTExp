# One test for both finite steps

This addresses question 1 of the fourth revision, including the clarification about duality. I get a finite construction **with a single additional principle**. It handles the groupoid step and the source step together. It uses just one instance, with the target pole ranging over the core of $C$. It needs neither a separate principle about mapping objects over groupoids nor a reversal operation.

I do not know how to construct the test itself from 1–8 or to prove it impossible. Thus this is a sufficient rule, with a way to restrict its scope. I make no claim of absolute minimality.

The key is to compare two sections of one cocartesian fibration. One must control two different ambiguities in a path between them. It can move in the base, and even a path over the base can have higher automorphisms. Postcomposition deals with the first, precomposition with the second.

## 1. A rule about a split map

Let $a:X\to Y$ be a preserving map of cartesian fibrations over $S$ with a preserving section $b$. Put $e=ba$, so $e^2\simeq e$. A subscript denotes base change.

Ask for the following data, all for this one input.

* A cocartesian fibration $B$ over $S$ with a preserving endomorphism $w$ and a section $k:S\to B$ with $\theta:w^2k\simeq wk$ over $S$. The section need not preserve lifts.
* An ordinary map $D:B\times_S X\to X$ with
  $$
           D(k,1_X)\simeq 1_X,\qquad D(wk,1_X)\simeq e .
  $$
  Neither the map nor the comparisons have a condition over $S$.
* When $a_h$ is invertible, $w_h$ is invertible. Only two substitutions are needed, a generic ordinary point and the single map $H\to S$ of (1) below. One can state the clause for a generic base change $h$.

This rule asks for no representation property, no dependence on arbitrary target objects and no general mapping objects over groupoids. Even idempotence of $w$ is needed only at $k$. The last clause never asks to infer global invertibility from the points. For the application the inputs can be confined to the split comparison in §3.

### Why this is sound

This verification is semantic, separate from the finite construction. In $\mathcal C$ use just $B=D_X(X)$ with the **total object** $X$ as target. The [source-variable result, §§3–4](https://github.com/AHartNtkn/CaTTExp/blob/73fa6729b0fef933b56fdd6818f72a6014ffa8e7/notes/conjectures/outbox/truncation-from-homs-at-points-source-variable.md) gives a cocartesian fibration and a preserving endomorphism $w$ induced by precomposition with $e$. On $l:L\to S$ its sections are maps $X_L\to X$, and the action on these is precomposition with $e_l$. Take the section $k$ classified by the identity, $\theta$ induced by $e^2\simeq e$, and the ordinary evaluation map. If $a_h$ is invertible then $e_h$ is homotopic to the identity over the new base. Precomposition is therefore an equivalence by the base-changed representing property.

## 2. The finite construction

Everything from here on uses 1–8 and the one rule above. Write $P_B(d_0,d_1)$ for the pullback of the diagonal of $B$ over $S$ along a pair of sections. Maps into it over a test $l$ are paths between the restricted sections over $l$. Form
$$
\begin{array}{ccc}
  H &\longrightarrow& P_B(k,wk)\\
  \downarrow && \downarrow {w_*}\\
  S &\xrightarrow{\ \theta^{-1}\ }& P_B(wk,w^2k).
\end{array}                                                     \tag{1}
$$
Thus a choice is a path $\gamma:k\simeq wk$ with a comparison $w\gamma\simeq\theta^{-1}$. This uses only finite pullbacks, with no cotensor in the slice.

**First observation.** If $a_l$ is invertible and the last clause applies at $l$, then $H_l\to L$ is invertible. Indeed the rule makes $w_l$ invertible. It induces an equivalence of the path objects in (1). Pull back that equivalence.

**Second observation.** The existence of a section of $H_l$ implies $a_l$ is invertible. This direction needs no application of the last clause.

To prove it, write $q:X\to S$ and $v:X_L\to X$. Evaluating $\gamma$ on $X_L$ gives an **absolute** path $\alpha:v\simeq ev$. Its projection to $S$ could trace a loop. Use the split map to cancel this loop. Let $\mu:e^2\simeq e$ be the contraction from $ab\simeq 1$ in the slice. Follow $\alpha$ by the reverse of
$$
          ev\xrightarrow{e\alpha}e^2v\xrightarrow{\mu v}ev.
$$
Indeed under $qe\simeq q$ the displayed loop projects to exactly the projection of $\alpha$, by naturality of that comparison and the fact that $\mu$ lies over $S$. Thus the composite path comes with a nullhomotopy of its projection, giving $v\simeq ev$ over $S$. Equivalently, first do the cancellation after projection to $Y$ using $ab\simeq1$, then project to $S$. Pair with the fixed projection to $L$ to get $1_{X_L}\simeq e_l$ over $L$. Since $a_l b_l\simeq1$ already, $a_l$ is an equivalence.

**The generic use is essential.** Substitute $l:H\to S$. The diagonal gives the section in the second observation. It follows that $a_H$ is invertible, so by the first observation $H\times_S H\to H$ is invertible. Thus $H\to S$ is a mono. There is no inference from contractibility at the ordinary points to monicity here. Without the equation imposed on $\gamma$ in (1), the first observation could fail even for the identity endomorphism.

Now suppose $a$ is an equivalence at ordinary points. The first observation at a point gives a lift to $H$. Pull back the mono $H\to S$ to $K=\operatorname{Core}(S)$. Every ordinary point of $K$ lifts. The finite mono test over a groupoid in the prompt (the two interval and globe pushouts using (D2)) gives $H_K\simeq K$. This precedes the argument in the prompt for arbitrary maps over a groupoid. In particular it requires no object of inverse maps. The endomorphism $w$ is invertible over $H$ as just shown, hence over $K$.

Apply step 2 of the fourth revision to $w$. It is invertible over $S$, and so is $w_*$ in (1). The pullback gives a section of $H$ over $S$. The second observation at $1_S$ gives $ba\simeq1_X$ over $S$.

All uses of a groupoid core here are for the finite cocartesian detection step and the preceding mono test. In particular $K$ can be an arbitrary groupoid, with no assumption that it is a set. The pushout for $w$ is $(S\times I)\amalg_{K\times I}K$, with $I=D^1$. To use (P) just once on this pushout, take the target to be the pushout itself and the map to be its cylinder leg. The restriction over every groupoid collapses by factorization through $K$. This gives the inverse to the projection by the pushout property and uniqueness of collapse, and is the only use of (P) in this detection.

## 3. Application to the requested inverse

Take $U=\operatorname{Core}(C)$, $y:U\to C$ its map, $S=C\times U$, $a=r_y$, $X=E_y$, $Y=B_y$, $b=d_y$. The restriction and degeneracy preserve the cartesian cells of the incoming comma cotensors, as in the reduction of the request. At a point of $S$ the two poles are ordinary points of $C$. The fixed-pole calculation identifies the needed comparison with the one for the $(n-1)$-truncated hom, so the hypothesis gives invertibility there.

Apply the one rule of §1 and the finite argument of §2. This gives $d_y r_y\simeq1$ and in particular proves invertibility of $r_y$. It did not require a preliminary passage to groupoids in both variables. Finally apply cocartesian detection to $r$ over its target pole, since its restriction to $U$ is exactly $r_y$. This is the second pushout, for $C$ and $U$. Thus $r$ is invertible and the given section $d$ is its inverse with the missing comparison $dr\simeq1$. The filler is obtained by the split-map reduction of the question.

**What remains.** The proof uses the proposed rule only for the specified incoming comparison. In the semantic verification $B$ represents a functor, but the rule uses only the listed section, endomorphism, evaluation and comparisons. A finite construction of that much of the dual suffices. I cannot currently remove that rule from this construction. The proof of soundness in presentable models should not be counted as such a removal.
