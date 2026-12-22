# Pulling a fibration back to a pasting shape

This is the finite calculation used in *Fibrewise localisation without straightening — solution*. It proves two facts used there.

1. Over a string of suspensions, either variance of fibration is the pushout of the adjacent restrictions along the vertex fibres. Over a suspension there is a second pushout, which attaches just one endpoint fibre to a fixed shape times the other fibre.
2. Pullback along a cartesian fibration preserves pseudo finite colimits. The proof treats the two orders of composition inside the given categories. It uses no involution.

## 1. Conventions and elementary calculations

Use unflagged complete Segal Θ-spaces, with completeness imposed at every finite depth. We use the following description of the definition. A test shape is a point or a string
$$
 T=[n]\!(K_1,\ldots,K_n)
$$
with adjacent homs the test shapes $K_i$, longer homs their ordered products, endomorphisms points and backwards homs empty. Write $\Sigma K=[1]\!(K)$. The Segal tests split strings at vertices and do the same inside any iterated hom. Thus, with vertices fixed, a string is evaluated by taking the product of the evaluations in its individual homs. All spaces of choices, matching conditions and pushouts below are derived. In particular a map of these nerves contains the compatibilities for **all** subdivisions and contractions of strings. We write $V$ for this category of higher categories, $A(x,y)$ for its internal morphism objects and $\operatorname{Map}$ for spaces of maps.

Here and below an argument on strings is levelwise in this definition. For example, composition depending on an input in $H$ means a map out of a cartesian product with $H$, including the action of its higher cells. It suffices to specify the operations on strings with the compatible restrictions to substrings, composites and units. This is the Segal description with the choices of composites retained up to coherent equivalence. No strictification of the input categories is intended.

**Strong maps** preserve all distinguished cells. In either variance, lifts with fixed input are unique up to contractible choice, by applying the defining hom pullback to two lifts, then to their composites. A distinguished lift over an equivalence is an equivalence. Pullback preserves fibrations and their lifts, by pulling back the hom squares and repeating in the homs. A family $U\times P\to P'$ over the base which is strong at each object of $U$ is strong for the product projection. Indeed the distinguished cells in the product have equivalence component in $U$ and distinguished component in $P$. To see the parameter assertion in higher degrees, split a product cell into the equivalence in the parameter and the cell with constant top parameter. The latter can still have a nonidentity lower parameter boundary. Write it as the cell at a vertex whiskered by that boundary, repeating one level lower on the parameter until reaching a vertex. This is the interchange square in a cartesian product, iterated in homs. Use preservation of equivalences and the whiskering condition in $P'$. These arguments apply at each depth, including to actions by hom objects.

### The two slices

Use $O(A)=\operatorname{Fun}^{\rm oplax}(D^1,A)$ with square
$$
 (u,v,d):f\longrightarrow g,\qquad d:vf\longrightarrow gu.
$$
Write $\operatorname{Out}_A(a)$ for the fibre at source $a$, and $\operatorname{In}_A(b)$ for the fibre at target $b$. For $f:a\to b, g:a\to b'$ in Out and $h:a\to b, j:a'\to b$ in In we have
$$
\begin{aligned}
 \operatorname{Out}_A(a)(f,g)&=
 A(b,b')\times_{A(a,b')}\operatorname{In}_{A(a,b')}(g),\\
 \operatorname{In}_A(b)(h,j)&=
 A(a,a')\times_{A(a,b)}\operatorname{Out}_{A(a,b)}(h).
\end{aligned} \tag{1}
$$
The maps on the left factors are composition with $f$ and $j$. To read (1) directly, the hom of squares with fixed ends has sides $s:u\to u'$, $t:v\to v'$ and comparison $(gs)d\to d'(tf)$. Fixing $u$ or $v$ gives precisely the two displayed slices. This calculation works in all degrees by currying the globe cylinder. In passing from a globe to its suspension, the two side faces become the two hom inputs and the mixed face changes order, giving the same calculation with the two sides interchanged. Equivalently, the mixed face on an $r$-cell in the parameter of $O$ has the parameter boundary followed by the two endpoint faces with signs $(-1)^r$ times the interval boundary. Removing the fixed side gives the cylinder in the indicated hom. This proves the formulas as maps on globes with boundary, compatibly with pasting.

Out projects cocartesianly and In cartesianly. At degree one compose on the free end with identity comparison. The hom square is a pullback by (1), since the two slices in the square have identical fixed end and ambient hom. These lifts exhaust squares with invertible comparison. Formula (1) now provides the next lifts in the other variance. Whiskering acts by composition on the variable side and pasting on the comparison. It takes an identity comparison to an identity comparison up to the composition constraints, also after passing to the next hom. More explicitly, in a slice with fixed source a preceding square supplies a fixed prefix to the variable comparison and a following square acts by postcomposition and a fixed suffix. For fixed target the roles are reversed. In the next hom this is a map of slices induced by a functor on homs and composition at the fixed end. Both operations preserve the lifts given by composing at the free end. This proves the assertion by induction on the degree of the test, with no bound on the fibre. It proves also that applying a functor to a slice, or composing at its fixed end, preserves these lifts. For the whole square object write $f:a\to b$, $g:a'\to b'$. Then the analogous two-variable formula has both $u,v$ free. Over $u$ its hom is the pullback of the target projection of the comma $(-\circ f)\downarrow A(a,b')$ along $g\circ-$. Over $v$ it uses the source projection of $A(a,b')\downarrow(g\circ-)$. The same proof for a comma of two functors works verbatim, with the side inputs mapped by the functors before pasting. In particular the source of $O(A)$ is cartesian.

### Strings with two or more colours

We give some detail on the mapping properties used below to make explicit why no general coend or bar colimit is needed.

Over the interval, write $A,B$ for the two fibres. Besides their own strings the data are mixed homs $M(x,y)$ with commuting actions by precomposition in $A$ and postcomposition in $B$, including all string coherences. We call this a module. Indeed any string which meets both colours has precisely one change of colour. Its Segal inputs are a string in $A$, one mixed hom and a string in $B$. Contracting inputs gives exactly the actions just described. This also constructs such a category from these data. Completeness holds within the fibres since no equivalence crosses colours, and in the homs by their own completeness. For fixed endpoint functors $a,b$ into any $Z$, extending them is giving a module map to $Z(ax,by)$, by the same description of strings. This applies to arbitrary targets, including when the endpoint images overlap.

For a middle colour $B$, a pairing
$$
 M(x,b)\times N(b,z)\longrightarrow P(x,z)
$$
is **universal balanced over $B$** if maps from $P(x,z)$ into any $D$ are equivalently coherent balanced maps of the two inputs into $D$. Balance means compatibility with moving the intervening $B$-string from one input to the other. Concretely the tests have inputs
$$
 M(x,b_0)\times B(b_0,b_1)\times\cdots\times
 B(b_{r-1},b_r)\times N(b_r,z)
$$
with the coherences for all ways of contracting the string, including at either end and inserting identities. One precise convention for the coherences is to take a cone of maps to $D$ on these inputs. For each $r$ take a family over the space of $(b_0,\ldots,b_r)$, with the two end faces acting on $M,N$, inner faces composing, and degeneracies inserting units. In particular at $r=1$ there is a path between the two ways of acting, at $r=2$ a triangle of paths, and so on. This defines a mapping property only. It is valid with any additional product parameter by cartesian closure. Here are the elementary rules we need.

* Either representable evaluates. For $M(x,b)=B(d,b)$, restrict at $1_d$. Its inverse acts on $N$ by the given $B$-arrow. To see the inverse homotopy on a whole test string, prepend $1_d$ and put the old first arrow in the string. Contracting that arrow on the left returns the test, and moving it right gives the evaluation formula. The insertion commutes with every remaining face and degeneracy, giving the homotopy with all its coherences. For $N(b,z)=B(b,d)$ append $1_d$ instead. The same proof identifies maps of one-sided representables with the corresponding arrows, with arbitrary parameters.
* The property passes to pointwise pushouts of pairings in $M,P$ with $N$ fixed, or in $N,P$ with $M$ fixed. Product takes the pushout to a pushout on each test string. Giving compatible tests into $D$ is therefore giving matching tests for the parts. Products by a constant parameter also preserve universality.
* Replacing an endpoint $B$ by $B'$ along $v:B\to B'$ is a pushout if its new mixed hom is universal for $M(x,b),B'(vb,y')$. Indeed against $Z$ a map of the new module is a balanced map compatible with the outside actions. Evaluate at $y'=vb$ and the identity. The inverse postcomposes in $Z$ by the given image of the $B'$-arrow. The preceding identity insertion gives both inverse homotopies. Replacing the first endpoint uses $A'(x',ua),M(a,y)$ and precomposition.
* A string category is the pushout of its first two-colour part and the remaining string along their common colour $B$ if for every later $z$ the hom from the first colour is universal for the two successive homs through $B$, via composition. Given maps of the two parts, compose their images across $B$. This gives precisely the balanced maps determining the missing hom maps. For clarity about associativity, take a string beginning in the first colour and ending beyond $B$. If it visits $B$, all cuts in the $B$-block give the balancing tests. If it skips $B$, replace the unique crossing input by the two inputs through $B$ with a variable intervening string. The remaining inputs are product parameters. Universality identifies the whole space of operations and homotopies on that string with the balanced ones. Contractions on either outside block are the given actions, and contractions meeting the crossing are composition in the two parts, by compatibility of the pairing with the outside actions. Thus the identifications commute with subdivisions, contractions and units. This proves the mapping-space assertion, including uniqueness of the coherences. Splitting off the last part uses the same argument with the unique crossing into the last colour.

These arguments use the nerve description of maps, including maps with parameters. In particular no step forms a category of all modules or takes a geometric realisation.

## 2. The finite calculation

For $K$ put
$$
 J_+(K)=\operatorname{Out}_{\Sigma K}(0),\qquad
 J_-(K)=\operatorname{In}_{\Sigma K}(1).
$$
Their endpoint fibres are $(*,K)$ and $(K,*)$. Their mixed homs at the $K$-end $k$ are respectively $\operatorname{In}_K(k)$ and $\operatorname{Out}_K(k)$, by (1).

We prove the following formulas simultaneously for the two variances. All are natural for strong maps over the shape and commute with taking a product by a parameter.

**String formula.** For a fibration $E\to T$, the total category is the iterated pushout of its adjacent restrictions along the intervening fibres.

**Suspension formula.** Over $\Sigma K$ let the endpoint fibres be $A,B$.

* In the cocartesian case there is a functor $t:K\times A\to B$. The mixed hom from $x$ to $y$, as a category over $K$, and the total category are
$$
 M(x,y)\simeq K\times_{B}\operatorname{In}_{B}(y)
 \quad\text{using } t(-,x),\qquad
 E\simeq (J_+(K)\times A)\amalg_{K\times A} B. \tag{2}
$$
* In the cartesian case there is a functor $s:K\times B\to A$, and
$$
 M(x,y)\simeq K\times_A\operatorname{Out}_A(x)
 \quad\text{using }s(-,y),\qquad
 E\simeq A\amalg_{K\times B}(J_-(K)\times B). \tag{3}
$$

Here the functors at vertices are given by the ordinary universal lifts. We will recover the entire parameter dependence from the mixed homs. Conversely the displayed mixed homs with the indicated actions give fibrations over the suspension for any $t,s$. In fact composing the free end in a slice gives the hom lifts by (1). At the outside level the arrows represented by identities at $t(k,x)$ or $s(k,y)$ have the required universal hom pullback, since there is no further change of colour. Whiskering uses the slice operations of §1. In particular the formulas account for all dimensions of the two fibres.

### Two consequences used in the induction

Suppose the formulas have been proved through shapes of height $d$, where a point has height zero and a nonempty string has height one more than the largest height of its adjacent homs. In that range they have the following consequences.

**B.** Suppose a balanced pairing has one input varying over $T$ as a fibration and the other constant over $T$. The output is a fibration of the same variance over $T$. Suppose the middle actions on the varying input and the pairing with fixed other input are strong over $T$. If the pairing is universal on each vertex fibre, it is universal on total categories.

Indeed apply the string and suspension pushouts to the varying input and output. They express each total category using only its vertex fibres times fixed shapes and pushouts. For example on a cocartesian suspension, write $M_0,M_1$ and $P_0,P_1$ for the ends of the varying input and output. With $N$ fixed the comparison on the two pushout diagrams is given by
$$
 \begin{array}{ccc}
 J_+(K)\times M_0\times N &\longleftarrow K\times M_0\times N\longrightarrow& M_1\times N\\
 \downarrow &\downarrow&\downarrow\\
 J_+(K)\times P_0 &\longleftarrow K\times P_0\longrightarrow& P_1 .
 \end{array}
$$
The intervening vertical map is $1_K$ times the pairing at zero. All three are universal balanced by the vertex hypothesis and the product rule. The squares, in particular the square on the attaching maps, are supplied by strong naturality. For the cartesian suspension replace the last vertex by the first and use $J_-$ at the other end. For an action or a pairing with a parameter, apply naturality to the strong map from the product by that parameter. This gives the same assertion for every intervening string, with all its contractions. The product and pushout rules of §1 now prove B. No assumption about preservation of pushouts by taking an arbitrary fibre occurs here.

**R.** Suppose $P(x)\to T$ is cocartesian, with a contravariant action in $x\in A$ by strong maps, and at each vertex $i$ it is represented as $P_i(x)\simeq A(x,a_i)$ with its action. Then there is $a:T\to A$ and an equivalence, respecting the action,
$$
 P(x)\simeq T\times_A\operatorname{Out}_A(x).
 \tag{4}
$$
For cartesian $Q(y)$ with covariant action and $Q_i(y)\simeq B(b_i,y)$ the formula is
$$
 Q(y)\simeq T\times_B\operatorname{In}_B(y)
 \tag{5}
$$
for $b:T\to B$.

To prove this, use the suspension formula on each adjacent part $\Sigma H$ of $T$. In (4) the attaching map is an action-compatible map
$$
 H\times A(x,a_i)\longrightarrow A(x,a_{i+1}).
$$
Evaluation at the identity gives $H\to A(a_i,a_{i+1})$. In (5) it is
$H\times B(b_{i+1},y)\to B(b_i,y)$, giving $H\to B(b_i,b_{i+1})$. The string Segal condition gives $a,b$. To check the attaching maps on the proposed right sides, use (1). In (4) the mixed hom between $f:x\to a_i$ and $g:x\to a_{i+1}$ is the pullback of $\operatorname{In}_{A(x,a_{i+1})}(g)$ by $h\mapsto a(h)f$. In (5) it is the pullback of $\operatorname{Out}_{B(b_i,y)}(f)$ by $h\mapsto g b(h)$. Thus the suspension formulas give exactly the same presentations. Here we use the normalisation that on a mixed hom already of the displayed slice form the extracted attaching map is the given map. This holds at height zero and is checked in the induction step below. Glue by the string formula.

For precision, R is natural also in outside variables. A parameterised map of representables in (4) supplies arrows between the representing objects in the forward direction. In (5) they run in the reverse direction. Commutation with the attaching map evaluated at the identity is precisely the square with the adjacent $H$-action, as a map with the whole parameter. For instance let $P(x,y)$ in (4) have a postcomposition action in $y$. Write $a_i(y)$ for its representing objects and $h_i(h,y)$ for the represented adjacent arrow. For $v:y\to y'$ the square obtained by evaluation says
$$
 a_{i+1}(v)\,h_i(h,y)\simeq h_i(h,y')\,a_i(v)
 \quad\text{on }H\times B(y,y').
$$
Indeed act on the identity of $a_i(y)$ by the attaching map and then $v$, or by $v$ and then the attaching map. Each side is the represented form of that composite. Thus the comparison is invertible on the entire product. For (5) with a precomposition action by $u:x\to x'$ the map of representables goes from $B(b_i(x'),-)$ to $B(b_i(x),-)$, so its representing arrow goes from $b_i(x)$ to $b_i(x')$ and gives the same square in that order. The squares identify the two assignments on $H$ as a cartesian natural family. More explicitly, a map on the product of the string with the parameter category is obtained by giving its vertex functors and the adjacent $H$-families of pseudo natural arrows between them, by cartesian closure and the string Segal condition. For a string of parameters use the same evaluation on its product of homs. Identity insertion from §1 respects all its contractions. In particular an additional covariant variable $y$ in (4) gives $a:T\times B\to A$, and an additional contravariant variable $x$ in (5) gives $b:T\times A\to B$. This also explains naturality when the acting category changes by a functor and the comparison of representing objects is invertible. Apply the functor to the represented arrows first, then use that comparison. The checks of the squares are unchanged. This argument also compares the equivalences (4) and (5) themselves on parameters. On the endpoint pieces of each pushout the comparisons are the given representable identifications. On the attaching pieces they are precisely the evaluated squares above. The pushout mapping property extends these compatible comparisons, including every parameter string. Thus the argument gives maps of modules with all action coherences.

### Induction step

At a point the string calculation is tautological, B is its own premise and R is the given representation. Assume the results through height $d$.

Over $\Sigma K$ of height $d+1$, the mixed hom of a cocartesian fibration is cartesian over $K$. At $k$ it is $B(t_k x,y)$ by the outside cocartesian lift. Its actions in both variables are strong by the whiskering axiom. Apply (5) to get $t:K\times A\to B$ and the first formula in (2). For the cartesian case the mixed hom is cocartesian over $K$ and represented at $k$ by $A(x,s_k y)$. Apply (4) to get $s$ and the first formula in (3). On an input already given by slices this recovers the original map. Indeed on every adjacent part of $K$ the calculation with (1) in R gives its action by composition, and evaluation at the identity returns that action. This verifies the normalisation recursively, starting with evaluation at a vertex.

For the pushout in (2) replace the upper endpoint of $J_+(K)\times A$ along $t$. The required pairing, with middle variable $(k',x')$, is
$$
 \big(\operatorname{In}_K(k')\times A(x,x')\big)
 \times B(t(k',x'),y)\longrightarrow M(x,y).
 \tag{6}
$$
Apply $t$ to the arrow into $k'$ and the arrow into $x'$, then postcompose. This is a map of the oriented slices, including all their comparison cells. For example on objects it sends $(l:k\to k',u:x\to x',w:t(k',x')\to y)$ to $w\,t(l,u)$. Varying $u$ gives the usual action by precomposition with $t(k,u)$ before $t(l,1)$, using the cartesian interchange in $K\times A$. Thus the formula also defines the map on the product of the parameters. It is strong over $K$ in the first factor by (1), as is the middle action. Over $k$ the first input is $(K\times A)((k,x),(k',x'))$, so evaluation proves universality there. B over $K$ proves it on the total categories. The endpoint replacement rule proves the pushout. For (3) replace the lower endpoint using
$$
 A(x,s(k',y'))\times
 \big(\operatorname{Out}_K(k')\times B(y',y)\big)\longrightarrow M(x,y).
 \tag{7}
$$
Apply $s$ and precompose. Over $k$ the second factor is the hom from $(k',y')$ to $(k,y)$ in $K\times B$. Use B in the cocartesian order. The maps (6) and (7) are compatible with the actions by functoriality of the slices and composition. A strong map preserves the representing lifts, hence the comparisons of the representing objects used in R are invertible. This proves the claimed naturality of both presentations, also for products since all the constructions then carry an additional unchanged factor.

It remains to justify the horizontal string formula at this height. In the cocartesian case split off the first part with hom $K_1$ and common fibre $B$. For $x$ of colour zero and $z$ of colour $j>1$, use
$$
 E(x,b)\times E(b,z)\longrightarrow E(x,z),\qquad b\in B.
$$
The first input and output are cartesian over $K_1$, projecting the longer base hom onto its first factor. Indeed for a cartesian fibration over a product, projection onto one factor is cartesian with lifts over that factor obtained by holding the others fixed. This follows by pasting the hom pullbacks for the fibration and the projection and repeating in homs. Such lifts exhaust the distinguished ones up to equivalence. Pairing with a fixed second input preserves them by whiskering. Over $k\in K_1$ the first input is $B(t_kx,b)$ and the output is $E(t_kx,z)$ by the defining pullback for the lift at $k$, with the entire remaining base hom left free. Evaluation and B over $K_1$ give universality. Split off the last part in the cartesian case. Now project to $K_n$, the second input varies cocartesianly and at $k$ is $B(b,s_k z)$, and the output there is $E(x,s_k z)$. Apply B over $K_n$. The splitting rule in §1 and induction on length finish the string formula. This uses B only on a single adjacent hom of smaller height. It does not assume a formula on products of shapes. This completes the induction.

## 3. Cartesian base change

Here is a useful way to use the complete Segal definition without a colimit indexed by all the cells of a category. Let $p:P\to S$ be cartesian and fix $Z$. Define a test nerve $R\to S$ by taking at $T$ the space of pairs
$$
 \left(\sigma:T\to S,\quad h:T\times_S P\to Z\right). \tag{8}
$$
Use restriction on both entries. This is a definition of spaces of diagrams with variable first entry. A path transports the pullback by the given equivalence of first entries and compares the two maps, and likewise for higher simplices. For example an $m$-simplex of the space of pairs is a diagram $\sigma$ with parameter the space $\Delta^m$ and a map to $Z$ out of the resulting pullback over $T\times\Delta^m$. Restrictions are pullbacks along the simplex maps. This description uses that the parameter simplex as a space contracts to any vertex, so it gives exactly the paths and higher paths of the indicated data. It does not require a dependent functor category over $S$. We verify that these spaces already satisfy the defining conditions for an object of $V$.

* For a string, first match the base diagram in $S$. Over that diagram the Segal test for (8) is the mapping property of the string pushout in §2.
* For a Segal test suspended once, the endpoint fibres stay fixed. On mixed homs we have exactly the unsuspended test for the other variance by the definition of fibration. Its pushout is pointwise in the two endpoints. It gives the pushout of the total categories since, for fixed maps of the endpoints, maps on the mixed module are tested on strings with one change of colour (§1). The same proof inducts on the number of suspensions. In this argument all the diagrams of pieces are connected with contractible indexing space, so that matching copies of the unchanged endpoints just gives those endpoints. For a Segal spine one may equally take binary cuts one at a time.
* Use the finite completeness test taking a three-arrow string and collapsing its $02$ and $13$ edges to identities. This tests an equivalence with left and right inverse data on the middle arrow. Indeed both composites being identities makes the middle arrow an equivalence, and then each choice of outside arrow with its triangle has contractible space of choices, by composition with an equivalence. Thus completeness identifies the resulting space with the object space. In $V$ the corresponding pushout of $[3]$ with two points along two intervals is a point by this test. For (8), after matching the base in $S$, it suffices to test the constant base string, since $S$ is complete. Over it all pullbacks are products with the same fibre, so product preservation of the pushout proves the test. For the suspended tests the base diagram factors up to equivalence through the suspension of the point, or its iterated suspension. Pass to the mixed homs as above. The indexing span here too has contractible indexing space (use the two collapses as separate legs).

For any $X\to S$ we consequently have
$$
 \operatorname{Map}_{/S}(X,R)\simeq
 \operatorname{Map}(X\times_S P,Z). \tag{9}
$$
Given the right hand map restrict along every $T\to X$. Conversely on a $T$-diagram of the pullback evaluate the assigned $h$ on the section specified by its $P$-component. These operations are inverse. In fact a $U$-diagram in $T\times_S P$ specifies a map $U\to T$ and a section after restriction, so naturality recovers the original $h$ on that diagram. This works unchanged on families, proving (9) as an equivalence of spaces.

The mapping property of a pseudo finite colimit over $S$, applied to $R$, now gives the mapping property of its pullback against every $Z$. This proves the cartesian assertion. The argument also works with the initial variance cocartesian. The two orders enter the induction at successive hom depths.

**Scope of the construction.** The use of Θ here is as a definition of the ambient categories and their maps. A space of pairs such as (8) is specified at each nerve level, and the condition for using it as a test category is proved above. There is no assumption that arbitrary maps have dependent products in $V$, that taking fibres commutes with pushouts, or that one can form arbitrary indexed colimits in $V$. The string tests run through all finite lengths and depths, as does the recursive definition of distinguished cells. This is a proof in the specified ambient category. It does not assert that an abstract syntax without a nerve interpretation has a constructor for (8).
