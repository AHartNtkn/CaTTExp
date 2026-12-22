# An obstruction to naturality confined to a single hom

**Convention.** As in `lax-cotensor-pushouts-followup-2026-12-22.md`, we use ordinary CaTT in each fixed hom and directed Gray composition across objects. The distinction affects which pastes have structural comparisons.

This argument uses **full T**, including a nonconstant diagram with a marked 2-generator and unmarked edges. Marks on the index are coherent, as in the pseudo pullback convention. Over a marked index generator the components of a modification must be marked. In particular the image of a cell under the universal cone has this property. We use the prescribed-boundary lifts, not an independent choice of $\eta$.

Write $G_W(X)$ for the following groupoid. Its objects are maps $W\to X$. Its arrows are marked 1-cells of the hom modulo the existence of a marked 2-cell with the given ends. Write $[a]$ for an arrow. Composition is in traversal order, written $a;b$. Use brackets also for arbitrary 1-cells in the larger **category** modulo marked 2-cells. Both quotients are legitimate by whiskering, composition, the inverse destructors and the ordinary hom coherences. An equation in either quotient gives an actual marked 2-cell by pasting. One can cancel in the larger category any arrow represented by a marked cell. A cell with such a representative need not itself have the judgment.

**Theorem (reduction in full T).** For $F,G:X\to Y$, a marked $b:F\Rightarrow G$ and a marked $t:x\Rightarrow x'$ between maps $W\to X$, consider the desired marked square
$$
             F t\,;\, b_{x'} \ \simeq\ b_x\,;\,G t.                 \tag{1}
$$
Here $b_x$ is prewhiskering and $Ft$ is postwhiskering. If (1) fails, **in the single hom of maps $W\to Y$** there are

* a marked automorphism $d$ with $[d]\ne1$,
* a path $c$ with $[c;d]=[c]$,
* a marked path $m$ parallel to $c$, and 2-cells $c\to m$ and $m\to c$ with no marks required.

All entries, including a marked witness of $c;d\simeq c$, are term constructions. In particular $c$ has a two-sided inverse up to possibly unmarked 2-cells. This is stronger than the mere failure of marking an interchanger. It rules out the obstruction in the entire class of models in which the underlying 1-cells are cancellable modulo marked 2-cells, even when the interchanger has no mark. It explains why the bit model in the companion analysis breaks at higher index marks.

Call the restricted cancellation test of §4 **(C)**. Under (C), (1) holds. Thus $b$ induces a natural isomorphism of functors on $G_W$. In particular an equivalence in the sense of the prompt acts by equivalences of these groupoids. The conclusion gives a new square. It does not certify the directed interchanger or identify the two squares by a marked 3-cell. Section 5 proves (1) at a terminal apex without (C).

## 1. A way to detect the identity

Suppose $a:P\Rightarrow P$ is a marked loop on $P:L\to Y$. If $l,l':W\to L$ are joined by a marked path, then
$$
                  [a_l]=1 \quad\Longleftrightarrow\quad [a_{l'}]=1.
$$
Use the one-vertex diagram at $Y$ with one marked loop labelled $1_Y$. Lift $(P,a)$ at $L$, with the usual unit adjustment. The map comparison identifies the universal loop pulled back along this lift with $a$ up to conjugation. Whisker that comparison by $l$ and $l'$. The given path, postwhiskered by the lift, has a marked vertex component and a marked edge square under the universal cone of the loop limit. Thus the two evaluated loops are conjugate, which proves the test. Nothing requires the conjugating path to be the image under $P$ of the original path.

Equivalently one can use a marked parallel pair of identity arrows with the two legs $1_P,a$, and take their ratio. This avoids using a loop index.

## 2. Keeping track of $b$ at an endpoint

Use a diagram with two vertices $X,Y$, two **unmarked** edges $F,G$ and the **marked** 2-generator $b$. A cone consists of
$$
 z:W\to X,\quad y:W\to Y,\quad r:y\Rightarrow Fz,\quad
 s:y\Rightarrow Gz,\quad A:s\simeq r\,;\,b_z .
$$
The last comparison is marked. Call $(z,Fz,1,b_z,\text{unit})$ the canonical cone at $z$. All formulas suppress associators and unitors. In each hom they are marked. Whiskerings of the diagram labels through a map use the corresponding full-support rebracketings of rule 1.

Two elementary facts about this diagram will be used.

* If a componentwise marked comparison to the canonical cone at $x$ has vertex components $p:z\to x$, $q:y\to Fx$, then
  $$
                   [r;Fp]=[q],\qquad [s;Gp]=[q;b_x].
  $$
  In particular $r$ has a marked representative $q;(Fp)^{-1}$, and cancellation using $A$ gives
  $$
                      [Fp;b_x]=[b_z;Gp].                          \tag{2}
  $$
  The same calculation uses inverses of the **vertex and edge** comparisons if the comparison is given backwards.
* Between two such cones, with $r,r'$ admitting marked representatives, **any marked** $u:z\to z'$ extends to a modification with marked vertex components. Only the vertex components are asserted marked in this statement. Take a marked representative for $v=r;Fu;(r')^{-1}$, using the representatives of $r,r'$. This gives a marked square $R:v;r'\simeq r;Fu$. For the other edge paste
  $$
   v;s'\ \simeq\ v;r';b_{z'}\ \simeq\ r;Fu;b_{z'}
   \ \longrightarrow\ r;b_z;Gu\ \simeq\ s;Gu .                   \tag{3}
  $$
  Use the actual directed Gray square for the middle step. If the transfor convention points the square the other way, traverse the display backwards, with the actual interchanger in its specified direction. The orientation of the required edge component agrees with that of the interchanger, as seen by applying the cone at $1_X$ with legs $1_F,b$ to $u$. Only the surrounding marked steps are reversed.

  At the 2-generator the required 3-cell compares the edge square pasted with the triangle on one end with the paste of the other triangle, $R$ and the interchanger. Substituting (3) cancels the extra triangle with its chosen inverse. More explicitly, in the orientation displayed, postcompose (3) by $A$ whiskered by $Gu$. Use the marked cancellation of the last factor against this whiskered $A$, leaving $(v;A')$, then $R$ whiskered by $b_{z'}$, then the whiskered interchanger. If the triangular comparison is written on the other side use the cancellation at $A'$ instead. Select the appropriate left or right destructor for this cancellation. The whiskering of a cancellation and the distributivity and reassociation cells are marked. This supplies the required **marked** 3-cell without reversing or marking the interchanger. This calculation uses the explicit triangle of the cone rule, including the mixed face from $u$ against $b$.

## 3. Producing the obstruction

Make two independent copies of the diagram in §2, joining the two $X$ vertices by a marked edge labelled by $1_X$, oriented to give a cone leg $d:z_0\to z_1$. There are no other generators. Write $L$ for its limit. In the universal cone write $Z_0,Z_1$ for the two $X$ legs and $D$ for the joining cell, removing the identity whisker. The following is a marked loop at $FZ_0$:
$$
        a=(FD\,;\,b_{Z_1})\,;\,(b_{Z_0}\,;\,GD)^{-1}.
$$
All its factors are marked just by rule 3.

Lift the cone with the canonical triangles at $x,x'$ and joining leg $t$ to $l_t:W\to L$. Also lift the cone at $x,x$ with joining leg $1_x$ to $l_1$. Let $z_i,d$ denote the corresponding entries of the **actual image** of a lift. The map comparison has marked components $p_i$ at the two $X$ vertices. Its joining square gives
$$
                      [d;p_1]=[p_0;t]
$$
for $l_t$, and the analogous equation for $l_1$. Equation (2) holds for each $p_i$. Substitute these three equations into $[a_{l_t}]$. It is the loop
$$
           [Ft;b_{x'}]\,[b_x;Gt]^{-1}
$$
conjugated by $[Fp_0]$. Prewhiskering the chosen inverse gives an inverse in the quotient by the whiskered law. The same computation at $l_1$ gives the identity by unit coherence.

It remains to connect $l_1$ and $l_t$. Work between their actual images. On the two $X$ vertices use the marked paths obtained by going out along the first map comparison, then by $1_x,t$ respectively, then back along the second map comparison. At the joining edge the required square is marked by the two joining equations. Apply the second fact of §2 independently at each triangle. This gives a modification satisfying **all index marks**. Its unmarked edges may have directed cells, so the lift $h:l_1\to l_t$ need not be marked.

Use the construction in §1 on $a$ with $l_1,l_t,h$. It yields a path $c$ intertwining the identity loop and $d=a_{l_t}$ by a marked square, since the vertex changes from the loop comparison are marked. Take $c$ to include these changes at the two ends. If $[d]=1$, equation (1) follows from the preceding computation.

## 4. What kind of path is $c$?

Write $P=FZ_0$. The detector has produced $H:L\to Y$ and a marked $e:H\to P$, the vertex projection of the map comparison. Up to marked structural changes,
$$
               c=e_{l_1}^{-1}\,;\,Hh\,;\,e_{l_t}.
$$
There is a 2-cell from this to $Ph$, or in the reverse direction, by the directed interchanger of $h,e$ and the marked cancellations. For the opposite direction use the interchanger of $h,e^{-1}$ and the same cancellations. If necessary identify the chosen one-sided inverses by the usual marked paste through their composite with $e$. Finally $Ph$ has a marked representative $m$ because $Z_0h$ is compared by the prescribed-boundary lift to the chosen marked path on the first $X$ vertex. This proves the unconditional assertion.

**(C)** asks for a marked $d\simeq 1$ given a marked loop $d$, a marked $c;d\simeq c$ and the displayed expression for $c$ up to marked comparison, with $e$ marked and $Ph$ having a marked representative. In the semantics, the two whiskerings of $e$ are equivalences, and its interchanger with any $h$ is an equivalence by inverting the second factor in the Gray product. Hence $c$ is an equivalence. Composition by it is fully faithful, so the supplied square lifts to a path $d\simeq1$ by cancelling $c$. This argument does not claim that general unmarked 2-cells can be cancelled. In particular the unrestricted test is unnecessary. For a syntactic alternative, it suffices to give a marked representative up to marked comparison for each such interchanger with marked **second** factor. That is stronger than the specific cancellation used here.

## 5. The test can be confined to endomorphisms of the identity

There is a stronger localization of the obstruction. Put $U=Fx$ and write $\delta=(Ft;b_{x'});(b_x;Gt)^{-1}$ at $U$. In full T one can construct a cell $k:1_W\to1_W$ and a marked comparison
$$
                         Uk\,;\,\delta \ \simeq\ Uk.               \tag{4}
$$
There are also possibly unmarked 2-cells between $k$ and $1_{1_W}$ in both directions. Here and in (4) insert the unit comparisons for $U1_W$.

**Proof.** Add a vertex labelled $W$ in §3 and a marked edge to the first $X$ vertex labelled $x$. Call the universal projection $T:L\to W$ and the edge $J:Z_0\to xT$. Use the identity at the new vertex and the unit comparison on its edge in both input cones. Write $p^i:Tl_i\to1_W$ for the new components of the map comparisons, $i=1,t$. The new vertex entry of the modification giving $h$ is $p^1;(p^t)^{-1}$. The new edge square is marked by the two map comparisons and the unitors. There are no new triangles. In particular
$$
                   [Th]=[p^1;(p^t)^{-1}].
$$
Conjugate $a$ by $FJ$ to give $\bar a$ at $UT$. The new edge square of each map comparison identifies its old $p_0$ with $J_{l_i};xp^i$. Thus at $l_1$ the new loop is trivial, and at $l_t$ it is $\delta$ transported back by $Up^t$.

Now use the two-vertex version of §1 with vertices $W,Y$ and two marked edges labelled $U$. The cone at $L$ has vertices $T,UT$ and legs $1,\bar a$. Denote the actual first vertex after lifting by $H:L\to W$ and its marked comparison by $e:H\to T$. Applying the universal cone to the lifted image of $h$ gives two marked squares, one per edge. Eliminate the common second vertex path using the square for the identity leg. In the coordinates given by the map comparison at $L$, the other square then says
$$
 [\bar a_{l_1};U c]=[U c;\bar a_{l_t}],\qquad
 c=e_{l_1}^{-1};Hh;e_{l_t}.
$$
This elimination only inverts legs and comparison components having marked representatives. It never inverts the vertex path. Transporting by $Up^1,Up^t$ gives (4) for
$$
                    k=(p^1)^{-1};c;p^t.
$$
Finally the two interchangers of §4 compare $c$ in both directions with $Th$, giving the assertion about $k$.

If $W$ is terminal, every path in $\mathcal K(W,W)$ has a marked representative. Indeed lift the empty modification at its ends and then lift the empty 2-modification to compare the two paths. Thus $[Uk]$ is invertible, and (4) proves (1) **at the terminal apex in T**. The same proof applies whenever the action by $U$ of every such identity endomorphism is left cancellable on marked loops modulo marked 2-cells.

For a general apex this proof stops at (4). Two arrows in opposite directions between $k$ and the unit do not on their own exhibit an equivalence. The path $h$ was lifted using (3) on unmarked edges, so rule 3 does not give its mark. Replacing $Hh$ by $Th$ modulo marked 2-cells just because $e$ is marked would require another naturality assertion, this time at an unmarked input.
