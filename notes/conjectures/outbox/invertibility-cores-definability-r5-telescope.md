# Replacing the dense presentation by a single sequence

This note removes the need for a small dense subcategory and general small colimits in the conditional low-cut argument. It gives two precise alternatives to the completion step. Neither alternative assumes that monos can be detected by ordinary globes.

Fix $d\geq1$ and $Y$. A map into $Y$ passes if it sends cells of degrees $1,\ldots,d$ to equivalences, with the groupoid parameters of the question. Put $D=D^d$, $S=\partial D^d$ and let $V\hookrightarrow[D,Y]$ be the full restriction on the prescribed principal cell and its positive faces. For $a:A\to Y$ put
$$
 K(a)=A\times_Y A,\qquad
 B(a)=[S,A]\times_{[S,Y]}V .
$$
These are defined even when $a$ is far from monic.

The finite inputs used below are as follows.

* Passing is closed under finite pseudo colimits over $Y$.
* If $a$ passes, the map $B(a)\otimes D\to Y$ passes. It suffices to have the boundary test at $d$, since the boundary already maps through $A$.

The low-cut note gives the first input under its testing assumptions and the lower-cut lifting rule. The second is also obtained there for $d=1$ from the same finite argument. The rest of this note is independent of how one proves those two inputs.

## 1. A sequence of finite constructions

Begin with $a_0$ the admissible globe evaluation. It passes because it factors through the sound globe image of the question. Given $a_n:A_n\to Y$, take the following finite pseudo colimit in the slice.

1. Attach $B(a_n)\otimes D$ to $A_n$ along $B(a_n)\otimes S$ by evaluation on the boundary.
2. In the result coequalise the two maps from $K(a_n)$ obtained by projection to $A_n$ followed by the attachment map. Use the **homotopy coequaliser over $Y$**. In particular, its path projects to the specified pullback comparison.

Call the output $a_{n+1}$ and the transition $i_n$. All legs pass by the two inputs and precomposition. Thus $a_{n+1}$ passes. The transitions provide a lift into $A_{n+1}$ on the entire arity at $A_n$ and a path
$$
 i_n\pi_1\simeq i_n\pi_2\quad\text{over }Y.
$$
No compatibility between the paths chosen at different stages is assumed. A sequence of composable arrows specifies a diagram on the ordered natural numbers up to contractible choice of composition data.

## 2. A criterion using only this colimit

Suppose the sequence has a colimit $a:A\to Y$, which passes. Suppose also that
$$
 \operatorname{colim}_n K(a_n)\longrightarrow K(a),\qquad
 \operatorname{colim}_n B(a_n)\longrightarrow B(a)
 \tag{1}
$$
are equivalences. It suffices for the specified cocones to exhibit the colimits. Then **$a$ models the low-cut signature**. Consequently the initial model is sound, and the lifting rule follows by the reduction in the question.

The point requiring care is monicity. The transition $k_n:K(a_n)\to K(a_{n+1})$ is homotopic to $\Delta_{n+1} i_n\pi_1$ by the coequaliser path. This is a path of maps to the pullback, since the original path is over $Y$. In particular it would be insufficient just to coequalise the two underlying maps with an unspecified comparison in $Y$.

For any object $T$, evaluate the diagonal tower by mapping into $T$. We have a map of inverse sequences of spaces
$$
 X_n=\operatorname{Map}(K(a_n),T)\xrightarrow{\Delta_n^*}
 Z_n=\operatorname{Map}(A_n,T)
$$
with compatible section $\pi_1^*$. Each transition $X_{n+1}\to X_n$ is homotopic to the composite through $Z_{n+1}\to Z_n$ and the section. Thus this map is an equivalence on inverse limits. Here are details to take account of possible higher coherences. For a point of $\lim Z_n$ take the tower of homotopy fibres with the basepoints supplied by the section. On $\pi_0$ and on all based homotopy groups of $X_n,Z_n$ the splitting identifies the image of each transition on $X$ with a subset of the image of the section on components, and kills the kernel on higher groups. For the latter, a free homotopy may change the basepoint by a loop, which still sends the trivial element to the trivial element. The split projection is surjective on homotopy groups at these basepoints. The exact sequence therefore identifies the higher groups of the fibre at the section point with these kernels. For components one only needs the component of $X_n$ containing the section point. Its preimage in the fibre is connected by surjectivity on fundamental groups at that point. The homotopy of the transition puts its entire fibre image in this component of $X_n$, since the points downstairs are joined to the selected point of $Z_n$. Thus each bonding map of fibres is trivial on based positive homotopy groups and constant on components. The inverse limit of this pointed tower is contractible. Indeed there is only the basepoint sequence of components and the sequential homotopy-limit exact sequence has trivial limit and trivial $\lim^1$, also for the pointed-set sequence computing components. Equivalently, use the description of a homotopy limit of spaces by points with paths between consecutive images. The path ambiguities on components are the orbits of the product of the fundamental groups, which act transitively when all bonding homomorphisms are trivial.

Now (1) and the colimit property identify this limit calculation with restriction along $\Delta:A\to K(a)$. Yoneda gives monicity. This avoids inferring equality of maps out of a sequential colimit just from uncoordinated homotopies on its stages.

For the boundary lift, each $B(a_n)\otimes D\to Y$ lifts to $A$ by the next attachment. Since $a$ is now monic, the spaces of these lifts are contractible, including all compatibility data. Tensor preserves the colimit in (1), giving the required lift on $B(a)\otimes D$. The restriction on the boundary agrees with the prescribed evaluation by monicity. The first inclusion supplies the globe evaluation and monicity supplies the kernel contraction. Apply initiality only at the invertible level.

## 3. A second criterion using compact tests

There is a separate way to check the conclusion, without either comparison in (1). Suppose the colimit exists and passes. Suppose a class $\mathcal T$ detects equivalences of the underlying category by mapping spaces and, for $T\in\mathcal T$, mapping out of $T$ and $T\otimes S$ preserves **this** sequential colimit. There is no smallness or density condition on $\mathcal T$.

Mapping out of $T$ turns the desired diagonal comparison into the filtered colimit of the space diagonals, since filtered colimits of spaces commute with finite limits. On these spaces the transition factors up to homotopy through the next diagonal, as in §2. Hence the colimit diagonal is an equivalence. Explicitly, its left inverse is induced by first projection. Its right inverse property on components and homotopy groups follows by representing a class at a stage and using the next transition. For based groups one can also use the split projection on the spaces of the kernel pairs. Every kernel element dies at the next stage, independently of the change of basepoint in that homotopy. The projection is split surjective at basepoints on the diagonal, and every component meets the diagonal in the colimit. This proves monicity by detection.

The arity comparison
$$
 [D,A]\longrightarrow [S,A]\times_{[S,Y]}[D,Y]
$$
is monic by composition into $[D,Y]$. Pull it back to $B(a)$. On mapping out of $T$, every point of the latter arity comes from a stage since maps from $T\otimes S$ preserve the sequence and the other entries of the pullback are fixed. It lifts by the next attachment. The pulled-back mono is therefore an equivalence on the testing spaces, hence an equivalence. This proves the required boundary operation.

## 4. What is left of the size problem

The assertion that the colimit passes follows, for example, if the tests for passing can be made with domains whose maps into this colimit factor through a stage up to a path. Alternatively one only needs the gluing argument of the low-cut note for this particular sequence. Neither alternative requires general filtered closure. In §2 even the commutation requirements are local to two explicitly displayed cocones.

This construction is a method of **proving soundness of the original finite term**. It does not add a sequential colimit former to the term. An abstract interpretation of the seven rules is not given comparison (1) or the compact tests of §3. Initiality alone does not justify identifying its carrier with the colimit in §1. The remaining completion question under this approach is whether a passing upper stage with the stated lifting properties can be produced inside the interpretation.
