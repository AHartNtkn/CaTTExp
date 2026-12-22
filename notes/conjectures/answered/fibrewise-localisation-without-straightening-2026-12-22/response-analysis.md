# Fibrewise localisation without straightening — solution

**Answer to Question 1.** Yes, in unflagged complete Segal Θ-spaces. In fact for **every** $a:X\to C$ the comparison
$$
 (X\times_C G)[W_X^{-1}]\ \longrightarrow\ X\times_C G[W^{-1}]
 \tag{1}
$$
is an equivalence. Here $W_X$ consists of the copies of $W_{a(x)}$ over the objects $x$ of $X$, with identity $X$-component. The localisation map is strong, meaning that it preserves the distinguished cells at every height. The resulting map to $C$ is cocartesian in the full sense of the question.

The companion *Pulling a fibration back to a pasting shape* (the file ending in `-pasting.md`) proves the finite pushout calculations used below and, in §3, the general cartesian base change assertion. We use both orders of the recursive lifting tests directly. No straightening theorem, classifier of fibrations or opposite-category operation is used. The proof is in the ambient category in the problem. In particular we can specify a nerve by giving its diagram spaces and verifying the defining Segal and completeness tests.

The main point is to compute the localisation **first over a suspension**. There the mixed hom is an oriented slice pulled back along a functor into the target fibre. After localising the endpoints, the new slice still supplies all the alternating lifts. The pushout calculation identifies that category with the required localisation. This avoids trying to compute a hom object of a general localisation.

## 1. Two preliminary observations

Use the notation of the companion. $I=D^1$, $\Sigma K$ has just one forward hom $K$, and $J_+(K)$ is the outgoing slice at $0$ in $\Sigma K$. In particular its endpoint fibres are $*,K$. All equalities of diagrams include the specified coherent identifications.

**Localisation with parameters.** For $u:A\to A'=A[V^{-1}]$ a localisation, maps $U\times A'\to Z$ are exactly maps $U\times A\to Z$ inverting the specified cells at each object of $U$. Indeed multiply the defining pushout by $U$ and curry. A cell of the cartesian functor object is invertible just when it is pointwise invertible. One direct check is to transport the naturality diagrams across the component inverses. The choices of inverse with its equivalence data are contractible, so the diagrams for composites and higher inputs are obtained by the same transport. In homs the argument repeats. Equivalently a map into the pseudo interval cotensor landing on equivalences contracts to its source by its tautological invertible square, and the same test applies in iterated homs. This gives the assertion on mapping spaces, including the uniqueness of the extension. We always take classes replete under equivalence, with the vertical identifications understood. Repeated representatives do not change an inversion test.

**Gluing strong maps.** The stated gluing axiom for objects and equivalences suffices to glue a compatible family of strong maps over a finite base pushout. Here is a proof in order to avoid assuming a stronger descent axiom. For a strong map $v:P\to Q$ over $S$ put
$$
 D(v)=(P\times I)\amalg_{P\times\{1\}}Q \ \longrightarrow\ S\times I.
$$
Over $I$ this has endpoint categories $P,Q$ and mixed hom $Q(vx,y)$ by the suspension calculation with $K=*$. It is cocartesian over $S\times I$. Inside either colour use the given lifts, and to cross colours first take the identity at $vx$, then the required lift in $Q$. The hom pullback for a lift inside $P$ tested against the other colour is precisely that for its image under $v$. The mixed hom maps are the hom maps of $Q$, and the only new whiskering at the lower end uses $v$ on homs. This checks every clause, including higher whiskerings. The description by the two colours shows that this construction commutes with restriction along $S'\to S$.

Glue these fibrations over the product of the base pushout with $I$. The resulting fibration $D$ has the desired two ends by uniqueness of gluing. Its projection to $I$ is cocartesian. Indeed composition of cocartesian fibrations uses successive lifts, with universality by pasting hom squares. Repeat in homs, where the two variances switch together, and apply whiskering to both projections of each lift. In this case the lifts to use over the interval lie over $(1_s,0\to1)$.

The suspension calculation over $I$ gives a map $v$ between the ends, over $S$ by applying the calculation to $D\to S\times I$ over $I$. It restricts to the original maps. Explicitly precomposition by the chosen crossing $e_x:x\to vx$ identifies the upper hom $Q(vx,y)$ with the mixed hom $D(x,y)$ over the same base hom in $S$, by the hom pullback. Under this identification the map on homs is postcomposition by $e_{x'}$ on $P(x,x')$. It preserves distinguished cells by whiskering, since the hom identification is an equivalence over the base. For 1-arrows, composing a lift with the crossing in either order gives lifts of the same base composite. Cancelling the first crossing in the hom pullbacks proves that the transported arrow is cocartesian. Thus the glued map is strong. Restriction of the crossing construction is coherent because its representing hom identifications are universal. The underlying map is determined by its pieces since the domain fibration pulls the base pushout back to a pushout.

## 2. Localisation over a single suspension

Let $G\to\Sigma K$ have fibres $A,B$ and let $t:K\times A\to B$ be the attaching functor from the companion, §2. Write $u:A\to A'$ and $v:B\to B'$ for the two fibre localisations. Each $t(k,-)$ is transport by the corresponding 1-arrow. Hence $vt$ inverts $W_A$ at each $k$ and extends uniquely to
$$
 t':K\times A'\longrightarrow B',\qquad t'(1\times u)\simeq vt.
$$
This is where transport stability enters. There is no extra naturality hypothesis on the marked arrows over higher cells of $K$.

Form the two-colour category with endpoints $A',B'$ and mixed hom
$$
 M'(x',y')=K\times_{t'(-,x'),B'}\operatorname{In}_{B'}(y')
       \longrightarrow K. \tag{2}
$$
The actions use $t'$ and composition. By the suspension calculation this is cocartesian, with total category
$$
 E'=(J_+(K)\times A')\amalg_{K\times A'} B'. \tag{3}
$$
The comparison from $G$ is $u,v$ on the ends and applies $v$ on the oriented slices using the displayed compatibility of $t,t'$. This sends the 1-lifts represented by identities to 1-lifts. On (2) the cartesian lifts are given by precomposition, and its hom maps are pullbacks of outgoing slices, then incoming slices, and so on by formula (1) of the companion. Applying $v$ preserves all these lifts. Whiskering at the source uses the action of $t'$ and whiskering at the target uses postcomposition. Both preserve the recursive lifts by the same slice formulas. The hom maps within either colour lie over a point and the backwards ones are empty. Thus the comparison is strong.

To verify the universal property take $h:G\to Z$. By the original pushout it is given by maps on $J_+(K)\times A$ and $B$ agreeing on $K\times A$. If $h$ inverts the marked arrows at the two ends, the first map inverts $W_A$ at the lower vertex. At every upper vertex $k$ it also inverts $W_A$, because its restriction there is the second map composed with $t(k,-)$. These are all the vertices of $J_+(K)$. The parameter observation extends both maps to the parts of (3) and extends their matching homotopy uniquely on $K\times A'$. Conversely every map from (3) has those inversion properties. This is an equivalence on mapping spaces by the pushout, so (3) is the required localisation under $G$ and over $\Sigma K$.

We will use a slightly more general formulation. **Any strong map over a suspension whose endpoint maps are the specified localisations is the total localisation**, provided the classes are transport stable. Indeed the pushout presentations are natural for strong maps, so the same mapping-space calculation applies to it. The corresponding statement over a point is immediate.

## 3. Strings, including changes of shape

For $\sigma:T\to C$ a test diagram, write $G_\sigma=T\times_C G$ and let $L_\sigma$ be its localisation at the copies over the vertices of $T$. All these localisations are finite pushouts, using the space of arrows being inverted as a single parameter.

Split $T=[n]\!(K_1,\ldots,K_n)$ into its adjacent suspensions. This is a finite pseudo pushout presentation by the Segal condition. Glue the fibrations constructed in §2 and their strong comparison maps along the vertex localisations, using §1. The total categories before and after gluing are the corresponding pushouts by cocartesian universality. Mapping to $Z$ shows that this map of pushouts is the localisation, since the inversion conditions are just those on the parts, with precisely the same vertex conditions on the overlaps. In particular $L_\sigma\to T$ is cocartesian, its vertex fibres are the prescribed localisations and $G_\sigma\to L_\sigma$ is strong. This proof also extends the last observation of §2 to **any strong map over a test shape** with those vertex localisations.

For **any** map of shapes $r:U\to T$ the canonical comparison
$$
 L_{\sigma r}\longrightarrow U\times_T L_\sigma \tag{4}
$$
is an equivalence. The map from $G_{\sigma r}$ to the right hand side is the pullback of a strong map, with the correct vertex localisations. Apply the preceding observation on $U$. In particular this argument includes maps hitting a long composite, degeneracies and maps acting inside a higher hom. It never assumes that the fibre of a pushout can be computed term by term. The comparisons are coherent since the maps $L_{\sigma r}\to L_\sigma$ come from functoriality of the localising pushouts, or equivalently from the contractible spaces of extensions under $G_{\sigma r}$.

## 4. Passing to the base $C$

Here are the details of this passage. They matter because the base need not admit a finite presentation. Define a nerve $Y\to C$ by giving its space at each test shape $T$ as the space of pairs
$$
 \big(\sigma:T\to C,\quad s:T\to L_\sigma\ \text{over }T\big).
 \tag{5}
$$
Restriction uses (4). As in (8) of the companion, this specifies spaces of diagrams, with paths given by equivalences of the data. For an explicit finite construction of this space of pairs, put $B=\operatorname{Map}(T,C)$, a space, and pull $G$ back by evaluation $B\times T\to C$. Localise this pullback at the vertical marks over its objects, writing $D\to B\times T$ for the result. Its fibre at $\sigma$ over $B$ is $L_\sigma$. Indeed $\{\sigma\}\to B$ is cocartesian since all cells in $B$ are equivalences. The lifting tests allow equivalence of the given diagrams, so identity lifts suffice after transporting the input. Thus cocartesian universality over the **space** $B$ applies to this pushout. The pulled-back marking space consists of the marks at the vertices of $\sigma$, since transport along a path of diagrams carries the marks into one another. Now (5) is the finite pullback
$$
 B\times_{\operatorname{Map}(T,B\times T)}\operatorname{Map}(T,D)
$$
using the graphs of constant maps to $B$. This construction also gives the restrictions in (5) on whole spaces. For $r:U\to T$ compare the two localisations over $B\times U$ by (4) in each fibre over $B$. A map over a space which is an equivalence on its fibres is an equivalence, as seen by evaluating on each shape and taking fibres at constant diagrams (each test shape has contractible groupoid completion by its string and suspension decomposition). We verify the nerve conditions directly.

For any $\sigma:T\to C$ there is already an equivalence **of nerves**
$$
 T\times_C Y\simeq L_\sigma. \tag{6}
$$
Indeed over $r:U\to T$, a section in (5) is by (4) precisely a map $U\to L_\sigma$ over $r$, compatibly with restriction. For a Segal test on $Y$, match the base diagram in $C$ first. Over a fixed matching diagram $\sigma$ the remaining test is the same test in (6) over the corresponding maps into $T$. It holds since $L_\sigma$ is a category. For completeness, including inside homs, use the three-arrow test in §3 of the companion. The matched base data are equivalent to the constant test on a point, or to its iterated suspension, since $C$ is complete. Apply (6) for that point or suspended point, over the specified collapsed diagram. This proves completeness. Thus (5) defines an object of the chosen ambient category. This argument does not glue fibrations by an infinitary descent axiom.

There is a map $G\to Y$ taking a diagram over $\sigma$ to its image section. It inverts $W$ by (6) at points. To see that it is the localisation, given a map $h:G\to Z$ inverting $W$, extend
$$
 G_\sigma\longrightarrow G\xrightarrow{h}Z
 \qquad\text{to}\qquad h_\sigma:L_\sigma\longrightarrow Z.
$$
These extensions are coherent in $\sigma$. More explicitly, on a string of restrictions ending in $T$ the required compatibility is an extension from the original pullback at the smallest test to its localisation. Restriction on those mapping spaces is an equivalence onto the inverting components, so it lifts the given homotopies, with all prescribed boundary data, up to contractible choice. Equivalently one can use functoriality of localisation into $(Z,\text{equivalences})$. On (5) return $h_\sigma s$. This defines the inverse on mapping spaces. Starting with a map $Y\to Z$, the extensions are exactly its restrictions along (6), and evaluation on the section recovers the starting map. Starting with $h$ gives $h$ on every test diagram of $G$. These constructions also apply to families of maps. Consequently $Y\simeq L$ under $G$ and over $C$.

This proof works with $X\to C$ in place of the identity base change. Indeed for a test $T\to X$ the pulled-back input and markings coincide with those for the composite into $C$. Formula (5) therefore gives (1). In particular $L_c\simeq G_c[W_c^{-1}]$. Pullback of the localising pushout along the pseudo arrow source does give the localisation in this problem. To see this for the literal pushout, put $P=X\times_C W$. Pulling back its two attaching terms gives $P\times I\to P$. Although $P$ may have noninvertible arrows, the pushout along this map tests inversion precisely at the **objects** of $P$ by §1. These give exactly $W_X$ up to equivalence. In detail an identification of the base of a marking with $a(x)$ transports the mark along that equivalence, and conversely every marking at $a(x)$ occurs with identity identification. This proves commutation for the specified span even though the pseudo arrow source is only 1-cartesian. For the oriented arrow source one also has the general cartesian result of the companion.

## 5. Detecting the global lifting and whiskering conditions

For clarity we spell out why (6) proves the full fibration assertion. In each positive degree call a cell selected if it is distinguished in the pullback to its own base globe, using the tautological lift of the cell to that pullback. The test is unchanged inside any larger test diagram containing the globe. Indeed restriction preserves distinguished lifts. Conversely compare with a distinguished lift of the same input in the larger diagram. After restriction the two lifts agree up to equivalence over the input by uniqueness. Projecting the equivalence back proves the converse. This works with either prescribed end and at every iterated hom.

* For an arrow $f:x\to y$ selected over $k$, and $z$ arbitrary, the required square says
$$
 L(y,z)\longrightarrow C(q_Ly,q_Lz)
 \times_{C(q_Lx,q_Lz)} L(x,z)
$$
is an equivalence. Test over every diagram $H\to C(q_Ly,q_Lz)$ with $H$ a test shape. Put $k$ first and this diagram second in $[2]\!(*,H)\to C$. More explicitly, writing $D=C(q_Lx,q_Lz)$, the two homs in that test are $H\times_{C(q_Ly,q_Lz)}L(y,z)$ and $H\times_D L(x,z)$, the latter using composition with $k$. The hom pullback for the selected first arrow in (6) is exactly the displayed comparison after that base change, since both the second and the long hom of the test string are $H$. These tests detect equivalence by evaluation on diagrams over each $H$. For a cartesian arrow put it last in $[2]\!(H,*)$ and use the incoming homs.
* Fix $x,y$. For a test $K\to C(q_Lx,q_Ly)$, pull back along the associated $\Sigma K\to C$ and take the mixed hom at $x,y$. This gives exactly the restriction of $L(x,y)\to C(q_Lx,q_Ly)$ to $K$. It is cartesian by (6) and the hom clause for the fibration over the suspension. The preceding arrow proof in its incoming order proves the universal property for selected lifts there globally. Iterate inside homs, suspending the test once for each fixed pair of ends. The variance alternates at each step. Existence with prescribed input comes from the single globe pullback at that depth. Thus we have all the lifting clauses of (b), and uniqueness identifies the selected lifts with all the universal ones at each stage.
* To whisker a selected higher cell on either side, put its base globe between the two whiskering arrows in a test string, using identities if necessary. In an iterated hom suspend this string back to the original level. By (6) whiskering preserves the distinguished cell in that test, and restriction to the globe of the composite proves the global assertion. This proves (c), including the whiskerings in the recursive definition. Finally $G\to L$ preserves every distinguished cell because it does so over its base globe by §3.

This proves Question 1 without a height bound. Neither the additional-principle alternative in Question 2 nor the fallback in Question 3 is needed.

## 6. What “vertical” means for the optional markings

For cells **in the object fibres**, the proof applies without change in any specified degrees if the maps $t(k,-)$ take the marks to cells inverted in the target localisations. The pushout now uses the indicated globe collapses. The argument only uses their universal inversion property with cartesian parameters. For a family of degrees use the packaged attaching map in the question when supplied. No extra whiskering closure is needed in this reading.

There is a distinction if “over an identity” allows an identity **on a nonidentity base cell**, with only forward closure under whiskering and hom transport. The assertion with the same fibre formula and preservation of lifts is then false. Take $G=I\times D^2\to I$, write $\alpha:p\Rightarrow q$ for the generating 2-cell of $D^2$, and mark $(0\to1,\alpha)$ and its whiskerings and equivalence translates. All lie over the identity 2-cell on $0\to1$. No whiskering can return this arrow to a vertex. The relevant base hom is a point so hom transports impose no further condition. Take the degree-one class empty.

If the claims held, the crossing $e=(0\to1,1_{\mathrm{source}(p)})$ would remain cocartesian. Precomposition by its image would identify the upper fibre hom into the target of $p$ with the mixed hom over $0\to1$. It takes the upper copy of $\alpha$ to the inverted cell. This forces the upper copy to be invertible, contradicting the unchanged upper fibre. In fact the total localisation cannot invert that upper copy either. Map to the two-colour category with lower fibre a point, upper fibre $D^2$ and all mixed homs terminal, collapsing the lower and mixed parts and keeping the upper part unchanged. This map inverts every mark. Thus the distinction is essential and does not affect the original 1-arrow question.

## 7. Finite check and scope

The accompanying Python check uses the three-object chain for both endpoints and for $K$. It enumerates the 175 monotone maps from the square of the chain to the chain and all 16 pairs of choices of adjacent edges to contract. In each variance 1,045 choices fail the transport test after saturation. For the other 1,755 it compares the mixed orders from the slice formula with the orders obtained by identifying copies under marked whiskerings. It checks the directions of the lifts and closure under endpoint whiskering. In 1,378 cases at least one mixed hom grows. These are strict locally posetal calculations. The arguments for arbitrary fibres and higher coherences are the proofs in §§1–5 and the companion.
