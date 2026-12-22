# Endpoint detection from the walking square

The extra endpoint test (E) in the 2-core argument reduces to the **finite walking lax square calculation**. The proof works in every dimension and allows arbitrary lower faces at **both** ends. It also gives the fibre calculation needed to work with lax slices.

Here is the precise convention about free shapes. The walking square $I\otimes I$ is four edges with their vertices and one comparison between the two composite paths. In terms of pseudo pushouts, start with the cycle of four edges directed from one corner to the opposite one, and attach $D^2$ along $\partial D^2$ by the two paths. Use the direction in which a cell from $u:x\to y$ to $v:x'\to y'$ with sides $f:x\to x'$, $g:y\to y'$ has filler $gu\Rightarrow vf$. Reversing the square convention exchanges the comma descriptions. Use the ordinary principal mixed generator, so the top generator on the reassociated prism is the tensor of the first top generator with the square comparison. These are the walking square and mixed-cell conventions used in the graph examples. If only abstract biclosedness and a localisation map are meant, without the walking square presentation, this calculation is conditional on that presentation. No presentation of a tensor with an arbitrary object by its globes is used.

## 1. The hom of a lax arrow object

For fixed $u,v$ as above, write $Y(x,y)$ for the fixed-endpoint lax hom and put $C=Y(x,y')$. There is an equivalence
$$
 [I,Y]\,(u,v)\simeq
 \big(Y(x,x')\times Y(y,y')\big)
       \times_{C\times C}[I,C],                 \tag{1}
$$
where the map to $C\times C$ is $(f,g)\mapsto(gu,vf)$. The same description holds for fibred homs over a parameter $T$, taking products over $T$ and the relative lax arrow object (arrows constant over $T$).

To verify it, test by $M$, or $M\to T$ in the relative case. The left side specifies a diagram on $M\otimes I\otimes I$ with its two end arrows fixed. Tensor the walking square pushout on the left by $M$. Its edges give $f,g$ and the two prescribed arrows. The remaining datum is a diagram on $M\otimes D^2$ with prescribed parallel boundary. Since $D^2=\Sigma I$, this is exactly a diagram on $M\otimes I$ in the crossing hom with ends $gu,vf$. For variable vertices their diagrams are pulled back from $M$, constant in the extra interval. This is the mapping problem on the right of (1), including the comparison paths on the boundary. Composition in the edge formulas means composition of maps with a common parameter, given by tensoring the composable-edge pushout by that parameter.

For clarity about the principal cell, take $M=D^m$. The passage to the hom on the left imposes the constant ends on $D^m\otimes I$, giving $D^{m+1}$. The square filler on the right is the restriction along $D^m\otimes D^2$ inside the reassociated prism. Passing to the crossing hom reads its principal cell as the principal mixed cell of $D^m\otimes I$ in $C$. Thus the mixed cell for a globe of degree $m+1$ on the left becomes the mixed cell for degree $m$ in the last factor on the right, with one dimension removed. This is exactly the identification of principal atoms in
$$
 (M\otimes D^2)\amalg_{M\otimes\partial D^2}\partial D^2
       \simeq \Sigma^2 M
$$
when the boundary is fixed. With moving edge data one keeps the two whiskered paths as the boundary of the comparison. The atom is still the square filler tensored with the top of $M$. Taking a hom removes the two outer vertices only, and does not collapse either path. In particular the dimension count here is $m+2$ in $Y$ and $m+1$ in $C$.

## 2. A lax detection lemma

For $n>0$ let $b:D^n\to[I,Y]$. If both endpoint principal $n$-cells are invertible and the principal mixed $(n+1)$-cell is invertible, then $b$ is invertible.

At $n=1$ both endpoint diagrams factor through the groupoid core. Apply (A2) for $d=1$ and project. For $n=m+1>1$ take the fixed-endpoint hom between the two poles $u,v$ of $b$ and use (1). The two side $m$-cells are invertible by the endpoint hypothesis. Indeed $\sigma_{m+1}=\Sigma\sigma_m$ under the outer vertices. The $m$-cell in $[I,C]$ has invertible endpoint cells by whiskering those two invertible side cells. Its principal mixed cell is invertible by §1 and collapse in the fixed hom. Hence that $m$-cell is invertible by induction.

These projections detect invertibility in the pullback. Restriction along $\sigma_m$ on each mapping space is monic, so the path between the restrictions of the two collapsed diagrams to the common base lifts as well. This finishes the induction.

All statements about removing outer vertices in this proof concern $n>1$. A collapse at these dimensions preserves those vertices. Equivalently one takes the fibre of the absolute collapse comparison at the prescribed vertices, retaining their identifications. No relative collapse at two independently prescribed endpoints of a 1-arrow is asserted.

For a groupoidal parameter $G$ use the residual $G\backslash Y$ right adjoint to $G\otimes -$. Both $[I,G\backslash Y]\simeq G\backslash[I,Y]$ and the corresponding identities on globe evaluations follow by associativity. An invertible principal cell with parameter $G$ is exactly an invertible principal cell after this currying, by item 6. This proves the same result uniformly with those parameters.

## 3. Consequence for pseudo arrows

Apply §2 after $Y^I\to[I,Y]$. The mixed hypothesis is automatic by product localisation. The comparison is monic by the same localisation and reflects invertibility by collapse. Hence **the two endpoint evaluations jointly reflect invertibility in every positive degree**. There is no need for either endpoint map on the entire globe to have groupoidal image. In particular this discharges (E) of the 2-core note under the walking square convention, and gives the finite pseudo colimit closure there without an additional higher-dimensional endpoint axiom.

In the intended ambient the walking square convention holds by the free Gray product of the two intervals, for example Campion, arXiv:2311.00205, Example 3.2 and Corollaries 3.5 and 3.15. The calculation uses only that square and the globe suspension and boundary calculus of the question. It does not appeal to ambient cube density to deduce a formula about arbitrary parameters.
