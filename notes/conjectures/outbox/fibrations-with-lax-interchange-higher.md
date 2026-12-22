# The hom-wise axiom in higher categories

## 1. Answer and conventions

Use the actual arrow objects $B=\mathrm{Fun}^{\mathrm{oplax}}(I,E)$ and $B_m=\mathrm{Fun}(I,E)$, classified by $W\otimes I$ and $W\times I$ respectively. Use their base changes $A,A_m$ along $p$ at the source. Take the hom-wise condition literally at full height. On each hom the comparison $R$ has a right adjoint with invertible counit, i.e. the induced maps **into** values of that right adjoint are equivalences of mapping $(\infty,\omega)$-categories. The outside counit is lax. On the marked part it is strong. Equations on boundaries mean homotopy fibres. A recursive tower of weaker lax units in place of the hom adjunction would be a different definition. The prompt defines the hom adjunction explicitly only in dimension three, where its two hom objects are ordinary categories. Concretely for $y:W\to A$ and $z:W\to B$ we use

$$
 R:\mathrm{Fun}^{\mathrm{lax}}(W,B)(Ly,z)\to\mathrm{Fun}^{\mathrm{lax}}(W,A)(y,rz),\qquad V\mapsto rV\,\eta_y,\quad \Phi(Z)=\varepsilon_z LZ.
$$

**Result.** With this convention CF-L is the class of cocartesian fibrations with **$(\infty,2)$-categorical fibres**, or equivalently cocartesian fibrations in which all cells in dimensions at least three are distinguished. The condition is relative. The base need have no dimension bound. In particular the unrestricted straightening class is strictly larger. Adding a conjunct to CF-L cannot give it. Keep the marked 1-lifts and require the alternating hom lifting conditions below in place of the unrestricted hom adjunction. Equivalently use the comparison on the distinguished subcategory, marking mixed cells in every degree.

Here and below “distinguished” for a cocartesian fibration means cocartesian in odd degrees and cartesian in even degrees, recursively in homs, stable under whiskering. More precisely take the cocartesian cells of the even-opposite map and undo the duality. A cell above an equivalence is distinguished exactly when it is an equivalence. A fibre means the pullback over an object. We justify the fibre formulation in §5, since vertical cells in homs can initially have nonvertical boundaries.

References and conventions for the proof:

* Gepner–Heine, *Fibrations in Oriented Category Theory*, <https://arxiv.org/pdf/2607.18418>, §§2.2–2.3, Corollaries 2.3.23–24 for the hom formulas, 3.1.7 and 3.2.11 for the marked comparison, Definitions 3.2.2–9 and Proposition 3.2.12 for the recursive description, Propositions 4.3.7–9 and Corollary **4.3.15** for the distinguished comparison. Theorem 4.3.14 itself uses the anticocartesian convention. We use the even dual. On a cylinder $D^n\otimes I$ the distinguished test concerns the mixed $(n+1)$-cell, with the corresponding boundary tests.
* Loubaton, *Categorical Theory of (∞, ω)-Categories*, <https://arxiv.org/pdf/2406.05425>, Definition 3.1.1.15, Definition 3.2.2.15, Theorem 3.2.2.24(5) and its dual, and Theorem 4.1.4.2 with Corollary 4.1.4.3. His formulation uses marked left cartesian fibrations over the fully marked base. It is the fully marked corollary that has the cartesian functor object. To compare directly, his left cancellability is the 1-cocartesian hom pullback. Clause (5) gives marked lifts from a source and the dual condition on homs. Markings are stable under composition and lower whiskering by Definition 3.1.1.15. The marked lifts exhaust the universal ones, since two lifts with the same input and universal property are equivalent over that input. Conversely mark the distinguished cells. They have these closure properties and contractible spaces of lifts by the hom pullbacks, at each degree. Apply the alternating globe criterion of Theorem 3.2.2.24, with the sides as fixed by (5) and its dual. This compares the classes directly in complete Segal $\Theta$-spaces. The comparison uses inductive completeness throughout.
* All hom and pullback formulas are derived. We use complete Segal objects, so equivalences can be tested on the spaces of globes with prescribed boundaries. Testing all iterated homs on their cores suffices by the Segal condition. Write $M(x,y)$ for a mapping higher category and $M^\simeq$ for the core.

## 2. Two calculations with oriented arrows

Write $O(M)=\mathrm{Fun}^{\mathrm{oplax}}(I,M)$, $\operatorname{Out}_M(x)$ for its source fibre, $\operatorname{In}_M(y)$ for its target fibre. The hom between $f:x\to y$ and $g:x'\to y'$ in $O(M)$ has objects
$$
 (u:x\to x',v:y\to y',d:vf\to gu).
$$
It is the oriented pullback with first leg $v\mapsto vf$ and second leg $u\mapsto gu$. Between this object and $(u',v',d')$ the hom has objects
$$
 (s:u\to u',t:v\to v',\quad (gs)d\longrightarrow d'(tf)).
 \tag{1}
$$
This is again the oriented pullback, now with first variable $s$, second variable $t$. These descriptions specify the **whole** hom by the oriented pullback formula, including its action on parameters. Thus
$$
 \operatorname{In}_M(y)(d,1_y)\simeq
 \operatorname{Out}_{M(x,y)}(d),\qquad
 \operatorname{Out}_M(x)(1_x,d)\simeq
 \operatorname{In}_{M(x,y)}(d).
 \tag{2}
$$
In particular the first formula gives arrows **out of** $d$.

Here is a useful criterion for $P\to N$. If for every $d$ the map
$$
 \operatorname{Out}_P(d)\longrightarrow\operatorname{Out}_N(pd)
 \tag{3}
$$
is an equivalence, the map is a cocartesian fibration with every positive cell distinguished. Exchange Out and In for its cartesian dual. Conversely the stated fibration gives (3) by the distinguished comparison. In fact it gives the variable-source version
$$
 O(P)\simeq P\times_N O(N)
 \tag{4}
$$
at the source, since then the entire arrow category is distinguished.

Here are details of the forward implication to avoid assuming that fibrewise equivalences over a directed base are automatically equivalences. Taking cores in (3) gives contractible spaces of lifts of arrows with source fixed and target free. By (2) this repeats with alternating ends in every iterated hom. Call these the alternating lifting tests. For two maps over the same base passing the tests in the same variance, a map between them inducing an equivalence of cores is an equivalence. Indeed at a fixed source the cores of outgoing arrows are both equivalent to the same space of base arrows. Take fibres at the other endpoint using the equivalence of object cores. This gives the assertion on cores of homs, and induction repeats it at every depth. The argument starting at a target is identical. These tests are stable by pullback, since taking homs and cores preserves pullbacks.

For any $f:x\to y$ the map
$$
 P(y,z)\to N(py,pz)\times_{N(px,pz)}P(x,z)
$$
is an equivalence on cores. To see this fix a base arrow $k:py\to pz$. Composition with $f$ maps the contractible space of lifts out of $y$ over $k$ to the contractible space of lifts out of $x$ over $kpf$, over the same space of possible targets over $pz$. Take the fibre at $z$. Both sides of the display pass the alternating tests starting at a target, hence the display is an equivalence. Repeat in each hom, reversing the calculation at a target. Thus every cell has the required universal property. Whiskering stability follows since every cell qualifies. This proves the criterion.

## 3. Necessity

The marked adjunction gives 1-cocartesian lifts by the cartesian arrow comparison. In particular $1_x$ may be substituted for its chosen lift. Say $V$ is local for $R$ when
$$
 \operatorname{Mor}(U,V)\longrightarrow \operatorname{Mor}(RU,RV)
 \tag{5}
$$
is an equivalence for all $U$. These are precisely the essential image of the hom right adjoint. This follows by comparing the unit at $V$ with the identity using (5) and then using (5) into the reflected object. It works also when the counit is an equivalence. The same observation implies that the full category of local objects maps equivalently onto the base of $R$.

Fix $x,Y$ and put $M=E(x,Y)$, $N=X(px,pY)$. Take the hom comparison from $1_x$ to $z:x\to Y$, fixing the lower side at $1_x$ and its comparisons at the identity. This gives
$$
 U_z:\operatorname{In}_M(z)\longrightarrow\operatorname{In}_N(pz).
$$
Indeed $R$ retains the lower side, so (5) restricts by pullback to that fibre and the right adjoint takes values there over its specified lower side. The identity of $z$ is local by compatibility with the marked counit. Apply (5) into this identity and use (2). For every $v,z$ and $d:v\to z$ we get
$$
 \operatorname{Out}_{M(v,z)}(d)\simeq
 \operatorname{Out}_{N(pv,pz)}(pd).
 \tag{6}
$$
By §2 the maps of second homs are cocartesian fibrations with every positive cell distinguished. In particular **every 3-cell over an identity is invertible**, and the same is true higher up.

For $\alpha:k\to pz$ take the local lift $d:v\to z$ under $U_z$. It is cartesian for $M\to N$. Indeed apply (5) from any $m:w\to z$ to $d$. Over a base comparison $b:pw\to k$, $pm\simeq\alpha b$ with invertible triangle, the lifts consist of $t:w\to v$ over $b$ and $m\to dt$ over that triangle. This last cell is invertible by (6). Thus the space of factorizations with the given identification is contractible. This is exactly the pullback on cores for
$$
 M(w,v)\to N(pw,pv)\times_{N(pw,pz)}M(w,z).
$$
Both sides pass the tests of §2 by (6), so it is an equivalence in all degrees.

Stability under whiskering also follows from the actual counit, a point worth checking. A local lift into $z$ has the form $\varepsilon_z L Z$. Postcomposition by a pseudo square $V:z\to z'$ gives $\varepsilon_{z'}L(rV\,Z)$ by marked naturality. In particular this applies to $(1,k',1):z\to k'z$. Precomposition by a pseudo square between identity arrows amounts to precomposition by $L$ of its image, by the marked equivalence. For prewhiskering by $j:x'\to x$ the resulting square has lower side $j$ and target $z$. Locality at fixed lower side $j$ is the same In calculation with endpoint $zj$. Hence its filler is cartesian. Uniqueness of cartesian lifts transports these conclusions to all cartesian 2-cells. In dimensions at least three stability is automatic. This proves the recursive fibration criterion and the asserted additional restriction.

## 4. Sufficiency, including all parameters

Suppose $p$ is cocartesian and every cell of degree at least three is distinguished. Let $B_d\subset B$ be the distinguished arrow category. Its objects are cocartesian arrows, its arrows have cartesian square filler, and above that there is no further restriction apart from boundaries. We have $r:B_d\simeq A$ by the distinguished comparison. Choose its inverse $L$. On $A_m$ use the marked comparison. The marked choice maps into $B_d$ since all mixed cells there are equivalences, so the two choices agree over $A_m$ by the equivalence. In particular the marked counit is available.

First let $f=L y$ and $g$ be arbitrary. In $B(f,g)$ every square $P=(u',v',d')$ with cartesian $d'$ is local. To check (5), use (1) for the hom from $(u,v,d)$. Put $Q=E(x,y')(vf,gu')$ with $x$ the source of $f$ and $y'$ the target of $g$, and $Q_0$ its base counterpart. The second leg
$$
 E(y,y')(v,v')\to Q,\qquad t\mapsto d'(tf)
$$
is a pullback of the corresponding base leg. This is the pasted hom pullback for $f$ and cartesian pullback for $d'$. The first variable $s$ is retained by $R$. The intervening arrow out of $(gs)d$ lifts by (4) for $Q\to Q_0$. Substituting these two pullbacks into (1) proves (5) as an equivalence of categories. Every base square lifts this way. First take the cartesian lift at $gu'$ of the base filler, then use the hom pullback for $f$ to present its source as $v'f$ with the specified image. This also proves that local squares are exactly those with cartesian filler. They are stable by precomposition with $L$ of an arrow, by whiskering and composition of cartesian cells.

Here is the coherence argument that promotes the calculation at points to a single lax counit and all hom adjunctions. Form
$$
 H=(A\times B)\times_{B\times B}O(B),\qquad
 D=(A\times B)\times_{A\times A}O(A)
$$
using endpoints $(L,1)$ and $(1,r)$ respectively. The map $F:H\to D$ applies $r$ to the connecting arrow. An object of $H$ is $(y,g,V:Ly\to g)$. Let $J$ be the full subcategory on local $V$. For **any** $V$ and local $P$ the induced map on homs in $H,D$ is an equivalence. Indeed over varying sides $b:y\to y'$, $c:g\to g'$ the mixed datum is
$$
 cV\longrightarrow P Lb.
$$
For precision about varying $b,c$, put $K=B(Ly,g')$ and $K_0=A(y,rg')$. The full local subcategory $K_{\mathrm{loc}}\to K_0$ is an equivalence by the preceding paragraph. The functor $K\to K_0$ has a fully faithful **strong** right adjoint by (5), inverse on that subcategory. The arrow object $O(K)$ restricted at its target to $K_{\mathrm{loc}}$ therefore pulls back from $O(K_0)$ along its source and the target identification. One proof of this last assertion is to test maps $T\otimes I\to K$. For a specified starting diagram and local ending diagram, transposition identifies them with lax transformations in $\mathrm{Fun}^{\mathrm{lax}}(T,K)$. The strong adjunction acts on this functor category by postcomposition, giving the equivalence on these mapping spaces.

A strong unit or counit acts by using $(T\otimes U)\times I$ and the canonical projection from $T\otimes(U\times I)$ to it. Triangles are preserved by functoriality. This proves the pullback by Yoneda. Apply it to the two legs $cV,PLb$ of the oriented pullback, the latter local. This proves the asserted hom equivalence without treating pointwise equivalence of fibres as sufficient.

Hence $J\simeq D$ and $F$ has a fully faithful strong right adjoint $P$ given by this inverse into $H$. These uses of the strong adjunction criterion are just representability of the hom functors, with the comparisons induced by $F$ itself. The adjunction is over $A\times B$ since both functors retain endpoints and the unit corresponds to the identity. More explicitly the hom equivalences commute with endpoint projection, so the unit over the identity and its coherences lift with contractible choice.

Restrict $P$ to $(rg,g,1_{rg})$. Its connecting arrow gives a lax $\varepsilon:Lr\to1$ over the identity. At $L$ the identity is local, hence the triangle there. Over $B_m$ the marked counit is another such diagram of local objects, so $J\simeq D$ compares the two as diagrams. On all of $D$ the formula $\varepsilon_g LZ$ gives the same inverse, since its values are local. Finally apply $\mathrm{Fun}^{\mathrm{lax}}(W,-)$ to this strong adjunction and take fibres at the endpoints. The identification
$$
 \mathrm{Fun}^{\mathrm{lax}}(W,O(B))\simeq
 O(\mathrm{Fun}^{\mathrm{lax}}(W,B))
$$
is currying $W\otimes(-)\otimes I$. Thus the resulting adjunction is exactly the required hom-wise one. Its unit is the naturality cell of $\varepsilon$ at $V$ with the triangles inserted. Both that cell and the unit map to the identity into the same local target, so the hom equivalence identifies them coherently. This proves sufficiency.

## 5. Fibres and separating examples

For a cocartesian fibration, $E(x,Y)_f\simeq E_{pY}(f_!x,Y)$ by a 1-lift. For $v,z:x\to Y$ and $\alpha:pv\to pz$, the fibre of $E(x,Y)(v,z)$ over $\alpha$ is the hom from $v$ to $\alpha^*z$ in $E(x,Y)_{pv}$, by a cartesian 2-lift. Thus if the object fibres have dimension at most two, the second hom maps have space fibres. A cocartesian fibration with space fibres has all arrows distinguished, by factoring through a lift and a vertical equivalence. Its hom maps also have space fibres by the first formula (dually for a cartesian fibration). Iteration gives the claim in every degree. Conversely, all distinguished above dimension two implies all cells there in an object fibre are equivalences.

Take $E=D^3\to1$. It is a cocartesian fibration, and the distinguished comparison is an equivalence. Write its generator as $m:d\to d'$ with $d,d':v\to z$. At the identity source lift the marked counit forces the square $(1,z,1)$ into $z$ to be local. From $(1,v,d)$ to it over the identity the hom is $\operatorname{Out}_{[1]}(0)=[1]$, with objects $(d,1)$ and $(d',m)$. Its map to a point is not an equivalence. This counterexample already works if the hom adjunction is tested on ordinary homotopy categories retaining parallel 3-cells modulo **invertible** higher comparison.

Conversely $D^2\to1$ satisfies CF-L but the comparison on the **full** subcategory of $B$ on cocartesian arrows fails. Between identity arrows it forgets the choice $v\to u$ over $u$. At the upper endpoint of the walking hom interval the fibre is $[1]$. Thus neither meaning of “restrict to cocartesian arrows” gives CF-L. In the distinguished meaning it gives precisely ordinary straightening. For CF-L add the fibre bound to that comparison. In particular the marked 1-comparison alone has no hom-fibration clause.

## 6. Yoneda and the two directions of transfor

Let $S=a\downarrow C$. It is the free cocartesian fibration $\operatorname{Env}(a)$ of Gepner–Heine, *Fibrations*, §4.5, especially Proposition 4.5.4 and Theorem 4.5.6. Its fibre at $c$ is $C(a,c)$ by the fixed-endpoint arrow formula. Consequently **DJ as a package fails**. Already $C=D^4$, $a$ its source, gives the fibre $D^3$. The projection satisfies CF-L exactly when every $C(a,c)$ has dimension at most two. For all $a$ this says that $C$ has dimension at most three. Even then the marked generalized-element statement needs the qualification in §5 of **What the two cotensors imply**. For example restrict the radial family to the vertical arrow $(1,\alpha)$ over the walking $\alpha:f\to g$ of $D^2$. Its filler is an identity but its naturality projects to $\alpha$, so the family is not strong. In general the marked image consists of strong families of pointwise cocartesian arrows, by the marked comparison and its strong counit. At a point in the slice this means precisely an invertible filler. Indeed the canonical lift is composition with the base arrow, and its vertical factor is the filler in the fibre $C(a,c)$.

There is a useful positive answer for the other two clauses. For a target satisfying CF-L, evaluation at $\iota$ gives
$$
 \mathrm{Fun}^{\mathrm{cocart}}_C(S,E)\simeq E_a
 \tag{7}
$$
with cartesian functor objects by Theorem 4.5.6. Here maps preserve distinguished cells at **all** heights. Where both projections satisfy CF-L this is just strength. Indeed $L$ exhibits the distinguished arrow category over the whole comma. An equivalence of the two lift functors carries one such diagram to the other. Conversely preservation gives the comparison by inversion of $r$ there. To detect preservation of 2-cells, present any cartesian 2-cell as a square between identities. Degrees three and above in the target are automatic. This also proves independence of the lift functor, since every CF-L lift factors through $B_d$ by §§3–4. Explicitly $LZ$ is local by the triangle, hence has cartesian filler by §4. The comparison is thus between inverses to the same equivalence.

The section in (7) can be taken to be $tL(e!,\phi)$, where $t$ now denotes target evaluation. Here is a direct check. Write $\chi_x:e\to hx$ for the chosen lift. The square at $(k,\theta):x\to y$ has cartesian filler $c_k:h(k,\theta)\chi_x\to\chi_y$ over $\theta$. If $\theta$ is invertible this identifies the composite with $\chi_y$. Both $\chi_x$ and $\chi_y$ are cocartesian, so cancellation by pasting their hom pullbacks proves preservation. A 2-cell in $S$ over $b:k\to l$ from $(k,\theta)$ to $(l,\psi)$ has mixed comparison $\theta\to\psi(bx)$ by (1). It is cartesian exactly when this comparison is an equivalence. Indeed the hom projection is the pullback of source evaluation on the target slice of $C(a,c')$ along $k\mapsto kx$. The lift at $\psi$ is precomposition by $bx$ with identity comparison. Its cartesian property follows from (1) by pasting, and comparison with that lift is the stated vertical factor. The section sends this triangle to $c_k\simeq c_l(h(b)\chi_x)$ by (1). To see the invertibility explicitly, its mixed 3-cell in $E$ projects to the given equivalence, and every 3-cell is distinguished. Cartesian cancellation and the hom pullback for $\chi_x$ now show its image is cartesian. In that pullback the projection of the pair to the base has cartesian arrows detected on the $E$ side, since it is a base change of a cartesian fibration. Higher preservation is automatic. Thus the section is strong whenever strength is defined, and is the distinguished extension even if $S$ is outside CF-L.

### Why (7) also computes the requested cells

We give the change-of-enrichment detail, since (7) alone would not justify a conclusion about lax transformations.

For $p$ as above, in the functor category of **vertical** transformations of $U$-diagrams over a fixed diagram to $X$, the strong hom between two lifts is the full subcategory of the lax hom on transformations pseudo on every arrow of $U$. The same holds with oplax in place of lax. In particular all higher vertical cells between these transformations are included.

Here is a proof. More generally assume all cells over equivalences in degrees $>d$ are equivalences, and the same condition on iterated homs with the bound decreased by one, for $d=0,1,2$. The vertical functor category has dimension at most $d$. For $d\le1$ the strong and either directed version agree. Test first on disks, using that restriction to a colimit of shapes gives a limit in all three versions. It suffices to use disks and then their globular sums and density. For a point this is the fibre assertion. For a suspension $U=\Sigma V$ the vertical hom between diagrams $F,G$ is the oriented pullback of the two endpoint homs in the fibres over
$$
 K=\mathrm{Fun}^{\mathrm{lax}}(V,E(F0,G1))_{H},
$$
where $H$ is the fixed diagram of base homs. The legs are the two whiskerings of the endpoint components. This follows by taking the fibre at the identity in the suspension formula of Gepner–Heine, *Oriented Category Theory*, <https://arxiv.org/pdf/2510.10504>, Corollary 4.1.2, Proposition 4.1.6 and Corollary 4.1.7. For the strong version use the ordinary pullback and strong $K$, and for the opposite direction the opposite orientation.

By induction on the disk dimension $K$ agrees with its strong version and has dimension at most $\max(d-1,0)$. For $d=0$ the endpoint vertical categories are spaces, as is $K$, and all transformations are equivalences (the strong comparison gives objectwise detection). For $d=1$ the oriented pullback over a space is an ordinary pullback of spaces. For $d=2$ the oriented pullback is an $(\infty,1)$-category. Its full subcategory on equivalences in the connecting arrow of $K$ is the ordinary pullback, since the higher squares in $K$ commute up to equivalence. Equivalences in the strong $K$ are tested at objects of $V$, giving exactly the pseudo test on arrows crossing the suspension. This argument passes to limits, since compatible lifts through full subcategories are determined by their object condition. It proves the assertion for arbitrary $U$ and all heights.

For strong $h,h':S\to E$ let $t_x:\iota\to x$ be the radial arrows. Suppose a vertical lax $\kappa$ is pseudo on these arrows. For any $k:x\to y$ there is a cartesian 2-cell $b:kt_x\to t_y$ over its filler, with identity mixed comparison. Apply naturality of $\kappa$ to $b$. The resulting 3-cell is over an equivalence, hence invertible. It identifies the paste of $h'b$ with the invertible radial comparison with the paste of the comparison at $kt_x$ followed by $hb$ whiskered by $\kappa_y$. Both whiskerings of the images of $b$ are cartesian. Cancellation therefore makes the comparison at $kt_x$ cartesian, hence invertible since vertical. This is the comparison at $k$ whiskered by $ht_x$, up to an invertible factor. The hom pullback for $ht_x$ reflects equivalences with fixed base, so $\kappa$ is pseudo at $k$. For oplax the same cancellation works with the other functor. The paste beginning with the comparison at $kt_x$ ends in $h'b$ whiskered on the right, and the other paste ends in the invertible comparison at $t_y$. In either case it is the **last** cartesian factor that cancels.

Thus for the requested **lax** orientation, being pseudo against the contraction, being pseudo on its components, and belonging to the strong hom agree. Necessity follows by evaluation at points and sufficiency by the preceding argument and the strong square. Formula (7) now gives existence and contractible choices with prescribed boundaries at every height and reflection of equivalences. This uses neither an interchange inverse at two arbitrary directed factors nor an assumption that every lax map into a marked cotensor exists.

### What the oplax straightening formula says

Gepner–Heine, *Colimits in Oriented Category Theory*, <https://arxiv.org/pdf/2608.02592>, Corollaries 1.8.4 and 4.4.3, gives the **left** morphism object with $D^n\otimes F$ on total categories. The fibration paper, Proposition 5.1.4, specifies a map of fibrations into $\mathrm{Fun}^{\mathrm{lax}}(D^n,E)$ over the corresponding base diagram. Thus an $n$-parameter cell preserves distinguished cells including the mixed tests. Over a fixed base, positive mixed cells have degenerate image and must be equivalences wherever the input is distinguished. For a CF-L target only mixed degree two imposes a new test, once all parameter faces are included. It asks for pseudonaturality on cocartesian arrows, with distinguished endpoint functors. This is also sufficient by the mixed-cell description of cells in functor fibrations (the even dual of the cube and disk criterion in §4.2). No extra choice of higher cleavage is present.

On the representable source the oplax test also reduces to (7), by a different argument. Curry the parameter as above and pull back along the constant-diagram map of the base. This is a cocartesian fibration by Corollary 4.2.7(1). Its fibre at $a$ is $\mathrm{Fun}^{\mathrm{lax}}(D^n,E_a)$. Apply Theorem 4.5.6 and take cores. The result is $\operatorname{Map}(D^n,E_a)$ naturally in the parameter. This computes exactly the oplax distinguished cells by evaluation. Strong cells map to these cells by projection to the product, and evaluation commutes with that map. Thus on the representable both directions give the same answer through the strong cells. This gives a second proof for the oplax orientation.

On general sources the two directions genuinely differ. Over the point take the source $I$ and target $D^2=(f\Rightarrow g:0\to1)$. The maps selecting $f,g$ preserve distinguished cells. With endpoint components identities there is an oplax transformation from the first to the second, and no lax one since it would require $g\Rightarrow f$. The endpoint components are forced. The only distinguished arrows of $I$ over the point are identities. Thus even existence between these fixed maps differs. The data of CF-L specify objects and strong maps. They cannot turn the right-hand cylinder into the left-hand one on unmarked fibre arrows.
