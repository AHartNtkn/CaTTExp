# Exactness after coinductive completion

In the intended unmarked coinductively complete theory both comparisons hold. Here is a proof which distinguishes the two completions. The point is that the limit along finite-height **cores** describes the inductive theory. One needs a further argument for the coinductive one. We use relative lifting rather than a claim that mapping spaces out of coinductively complete globes commute with filtered colimits.

Write $\mathcal C$ for the inductive theory of Rezk-complete higher categories, $\mathcal D$ for the full subcategory of coinductively complete objects, $L$ for the reflection. We omit the fully faithful right adjoint from the notation. The two facts about this reflection used below are from Ozornova–Rovelli–Walde, arXiv:2603.11005, §5, in particular Lemma 5.28 and Propositions 5.29–5.30.

1. The units are $\infty$-surjective. This means existence of a lift up to homotopy against each $\partial D^m\to D^m$, including $m=0$, with the prescribed comparisons retained.
2. The reflection inverts $\infty$-surjective maps. Thus an $\infty$-surjective map with complete target exhibits that target as the reflection of its source.

We do not need a converse to 2. The lifting description gives stability under arbitrary pullback, finite composition and cobase change of the **test inclusion**. For the last assertion, map out of the pushout to translate the lifting problem to the original one. Equivalently these lifting conditions say the comparisons of spaces of fillers are surjective on components.

## 1. The inductive calculation

Filtered colimits in $\mathcal C$ are computed on the finite pasting diagrams, as explained in §1 of the countable-rule model note. Hence they commute with finite limits. They also commute with $[S,-]$ for $S=\partial D^d$. Indeed test the comparison by each globe $D^m$. The object $D^m\otimes S$ is a finite cellular object, hence compact in $\mathcal C$. It is obtained by tensoring with a finite union of faces and using the standard cellular presentation of a tensor of two globes. This uses the free Gray product on strong Steiner shapes and the attachment theorem for the free cells, see Campion, arXiv:2311.00205, Example 3.2 and Corollaries 3.5 and 3.15. A globe test on the comparison is therefore an equivalence of spaces. Globe tests suffice in this unmarked theory by the Segal description on pasting diagrams.

The same presentations show that
$$
 \partial D^m\otimes S\longrightarrow D^m\otimes S
 \tag{1}
$$
is a finite composite of pushouts of globe boundaries. For a globe in the second slot take the product atoms with first factor the principal $m$-atom, in increasing order of the dimension of their second factor. The other product atoms are already in the source. For the boundary in the second slot omit the principal second atom. Every attaching face either has proper first factor or occurs at a previous dimension of the second factor. Equivalently add the second-slot cells one by one. At a $j$-cell the relative inclusion is the pushout product of the two globe boundaries, attaching the single principal $(m+j)$-cell. This also works when $m=0$.

By adjunction, (1) implies that $[S,-]$ in $\mathcal C$ preserves $\infty$-surjections. Also $[S,Z]$ belongs to $\mathcal D$ when $Z$ does. For example use compatibility of the coinductive localisation with the Gray tensor (Campion, Theorem 3.14 and Corollary 3.15). Mapping into the residual turns a unit into an equivalence by tensoring with $S$ and mapping to $Z$. Thus the ordinary residual into a complete object computes its residual in the complete theory. The finite shapes in use agree in the two conventions.

## 2. The two comparisons

The natural numbers object in $\mathcal D$ is the ordinary discrete one by recursion. Objects graded by it split over the ordinary integers $n\ge0$, with disjoint union as total. One can see this in $\mathcal C$ on connected pasting shapes. Each summand of a complete object over the discrete base is complete by pullback, and the same union exhibits its coproduct in $\mathcal D$. Thus $Q$ is the ordinary sequential colimit in $\mathcal D$ by the mapping-space calculation with consecutive paths.

Let $A=\operatorname{colim}_{\mathcal C} X_n$, so that $T=LA$. For a fixed $Z\to Y$ in $\mathcal D$, limits are created in $\mathcal C$, and
$$
 \operatorname{colim}_{\mathcal C}(X_n\times_Y Z)
 \simeq A\times_Y Z\longrightarrow T\times_Y Z
$$
is a pullback of the unit $A\to T$. It is $\infty$-surjective with complete target. Applying $L$ gives **(a)**, with the canonical cocone.

For $d\ge2$ the connected $S=\partial D^d$ has constant grade in every diagram. More explicitly $[S,N]\simeq N$, by the two-globe pushout for $S$ and the monic diagonal of the discrete $N$. The fibre at $n$ of the residual of the total is $[S,X_n]$, by preservation of limits. We have
$$
 \operatorname{colim}_{\mathcal C}[S,X_n]\simeq [S,A]
 \longrightarrow [S,T].
$$
The final arrow is $\infty$-surjective by (1), and its target is complete. Applying $L$ gives **(b)**. Connectedness is used to identify the left side with the indicated graded construction. The commutation calculation for the external sequence alone would not remove the offset in degree one.

This verifies the specialised comparisons in the ordinary ambient as well. The proof uses the presentation by two theories and a lifting class for their comparison. Items 1–7 do not supply that presentation.
