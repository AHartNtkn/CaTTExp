# What the two cotensors imply, and the missing cancellation proof

This answers Question 1. The companion **The hom-wise axiom in higher categories** treats Question 2 and **Which descent gives a total object?** treats Question 3. Composition here is right to left. An equivalence of 2-cells means an inverse up to invertible 3-cells. In a hom 2-category use equivalence of objects and isomorphism of parallel arrows. No choice of strict inverse to an equivalence is implicit.

There are three distinct answers.

* The stated enriched limits force **every 3-cell to be invertible**. In this setting the two adjunctions coincide and the homotopy-slice version of DJ holds in all available degrees. With strict equations over the base the invertible-unit version is false, even in Cat.
* In strict 2-categories with lax transformations, using the actual pseudo arrow object, **CF-L⁻ implies CF-L** and **the canonical section is strong**. The proof works for arbitrary categories of 2-cells. It uses a modification between two *input* squares of the lift functor. The argument never cancels an arbitrary directed filler.
* On generalized elements in this model one must specify which families are being classified. The proposed unqualified marked essential-image statement is false. At points the desired statement holds. For arbitrary parameters there is an exact replacement below.

## 1. A representability obstruction

Write $B=[I,C]$, $B_m=[I,C]^{\natural}$, $I=D^1$, and $j:B_m\to B$. The assertion about **the same maps for every** $W$ says that postcomposition by $j$ is bijective on objects of the hom 2-categories. Apply it at $B$ to the identity to get $s$ with $js=1$, and at $B_m$ to get $sj=1$. In particular $j$ is surjective on 2-cells into $B$. But any 3-cell $d:f\Rightarrow g$ between parallel 2-cells into $C$ is the filler of the square with identity sides from $f$ to $g$. Hence $d$ is invertible. Conversely, if all 3-cells are invertible then the two square prescriptions agree. For representability up to equivalence one needs only a section up to equivalence. Transporting a square by equivalences of its ends preserves the property of having invertible filler, by pasting with the inverse squares and their unit and counit. This gives the same obstruction.

In particular an example with directed interchange cannot meet the literal assumptions. In the actual strict model a map $W\to B_m$ is a **pseudonatural** transformation of $W$-diagrams. A map $W\to B$ is lax. The two lists agree at the terminal parameter. The same distinction in the higher model is between $W\times I$ and $W\otimes I$.

## 2. The literal formal result

Use homotopy fibres for “over”, including the specified identifications on boundaries. Equivalently one can perform the normalized calculations with a section, identity unit and strict triangles when supplied. In the former convention write $R(V)=r(V)\eta_y$. Every hom adjunction $R\dashv\Phi$ of the question is an equivalence of groupoids. Its two directions are inverse by the given unit and counit. These equivalences are natural under whiskering, with comparisons given by the adjunction. For two choices $L,L'$ the comparison $L\to L'$ is the mate of the unit of $L'$ under $L\dashv r$. The reverse mate is inverse, since their composites and the identities have the same images with specified identifications under the fully faithful hom comparisons. The same argument transports the counits over the unit. Thus CF-L⁻ implies CF-L, the essential image is intrinsic, and restriction of $r$ to the full image is an equivalence. All these arguments can be made on the universal parameter (the domain of the transformations being compared).

For clarity, here is the representable proof. In $\mathcal G(W,E)$ an arrow $d:x\to t$ above $f$ in that image has
$$
 \mathcal G(W,E)(t,b)\simeq
 \mathcal G(W,E)(x,b)\times^h_{\mathcal G(W,X)(px,pb)}
 \mathcal G(W,X)(pt,pb).
$$
Indeed the fibre at $(z,k,\lambda: kf\cong pz)$ is equivalent to the space of squares $d\to z$ over $(1,k,\lambda)$, contractible by the hom comparison. Conversely this pullback property gives the equivalence with the chosen lift by factoring each through the other. Pasting and cancellation of pullbacks give composition and left cancellation. Identities have the property. For normalized strict data the same calculation for *specified* images of arrows and modifications uses $R\Phi=1$ and the unit over the identity. For example the bijection on modifications with given image follows by full faithfulness applied to two squares to the same target. This includes FF.

For $S=a\downarrow C$, put $d_{x,f}=(f,1):x\to (fx)$, writing $x$ for the arrow out of $a$. The counit at $(f,\theta):x\to y$ has sides $1,(1,\theta)$ and identity filler. These are internal formulas. Apply them to the universal pair and universal arrow to get $L$ and the counit. At a square from $(f,\theta)$ to $(g,\psi)$ with sides $(k,\delta),(l,\nu)$ and base filler $b:lf\to gk$, its defining equation is
$$
 \nu(l\theta)=\psi(g\delta)(b x).
$$
This is precisely the equality of the two target pastings for counit naturality. The source pastings are identities and the base square on each side is $b$. Thus the counit has identity naturality comparison, and both triangles are identities. This calculation uses only the square and modification rules of the weighted limits. The counit component is an equivalence exactly when $\theta$ is invertible.

For $e$ above $a$, lift the universal arrow $\phi$ from $e!$ to $h$. At $\iota$ this is a lift of an identity. On the universal $d_{x,f}$, the lift functor gives $h(d_{x,f})\chi_x\cong\chi_{fx}$, so left cancellation proves preservation. Equivalently, in the universal parameter, paste the lifted square with the source lift. Its invertible filler identifies the composite with the target lift. Applying the counit there now gives the strong comparison. This proof does not infer equivalence of an internal cell from testing global points.

Write $t:\iota !\to1_S$ for the contraction. For strong $h,h'$ the arrow $ht$ is a lift in parameter $S$ (apply the strong comparison to $t=L_\pi(\iota!,\phi)$). A quasi-inverse to evaluation on vertical transformations takes $\rho$ to the target of the square out of $ht$ given by $\Phi(\rho!,1,1)$ into $h't$, transporting along the comparison for $ht$. Evaluation gives back $\rho$ by restriction to $\iota$. For a proposed extension with its pseudo square this comparison simply takes the square as input. Full faithfulness compares it to the chosen square uniquely over the given image. On a prescribed modification of $\rho$ use the unique lift between these squares, and take its target. Its value at $\iota$ is the prescribed modification under the boundary identifications. Conversely any modification between extensions is forced by its compatibility with the squares (for naturality squares this is the modification axiom). Thus evaluation gives an equivalence on the indicated vertical hom groupoids. It reflects invertibility by extending the inverse and comparing composites. In this argument pseudo squares supply the invertible comparisons. No interchange at two directed factors has to be assumed invertible. If one starts with an arbitrary transformation and wants to forget the pseudo test altogether, this is also possible here by §1. That extra observation does use the collapse.

A 3-category has no further nonidentity degrees. The hypothesis lists no higher globes or family of higher marked cotensors. In the hom 2-categories the walking parallel 2-cell can also be tested by the square with identity sides, a pullback of the iterated arrow object. Higher strict globes test identities. A theorem about nontrivial cells at every height requires a different ambient hypothesis.

### Strict fibres

Take ordinary Cat, regarded as locally discrete in degree 3, and $q:1\hookrightarrow C$ picking $a$ in the chaotic groupoid on two distinct objects $a,b$. Here $r:1\to a/C$ picks $1_a$, and is an equivalence with the unique functor back as left adjoint. All marked conditions hold. No functor $a/C\to1$ lies strictly over $C$ since the projection takes a value $b$. Even a strict global section at $a$ in the stated sense is impossible.

The precise issue is lifting the comparison isomorphisms. For the requested construction one needs a representative of the lift over the specified source and base with the prescribed identification. Requiring this for the universal comma parameter is exactly normalizability to a section $rL=1$ with identity unit (transport the adjunction along the lifting isomorphism). A representable isofibration $r$ suffices. For extension with strictly specified value the exact object test on the vertical hom equivalence is surjectivity on objects. Since this equivalence is fully faithful, this is equivalent to being an isofibration (lift an isomorphism to the chosen preimage of its target by fullness, and apply faithfulness to the inverse equations). Otherwise use the boundary isomorphism as above. An equivalence of categories need not be surjective on objects. In the normalized strict 2-category calculation below the boundaries can also be normalized along the contraction at the initial vertex.

## 3. The directed calculation at points

Now work in strict 2-categories with their genuine arrow objects. All arguments in §§3–5 take place in ordinary categories of squares and modifications. They apply separately to any such hom model in which the axioms are imposed. In particular they do not use a false enriched representability assertion. Write $A=p\downarrow X$, $B=\operatorname{Arr}_{\rm lax} E$. For $y=(x,f:px\to b)$ put $Ly=\chi:x\to T$. First write the formulas with $rL=1$. A square out of $\chi$ to $z$ has data
$$
 (u,v,d:v\chi\Rightarrow zu),\qquad
 R(u,v,d)=(u,pv,pd).
$$
A modification $(s,t)$ satisfies $d'(t\chi)=(zs)d$. An object $P$ in this square category will be called local for $R$ if for every $V$ the map
$$
 \operatorname{Hom}(V,P)\longrightarrow\operatorname{Hom}(RV,RP)
$$
is bijective. By $R\dashv\Phi$ with invertible counit these are precisely the objects isomorphic to $\Phi Z$. Indeed the unit at a local object has a retraction by locality, and the other composite is the identity by locality of $\Phi Z$. This tests the actual naturality map without having to guess its inverse.

### The missing FF lemma

Assume **only CF-L⁻**. Let $i_Y=(Y,1_{pY})$, $d_Y=L i_Y:Y\to T_Y$. It is an equivalence. For instance the marked comparison at $1_Y$ gives a quasi-inverse $c_Y$, and the two pseudo squares to and from the identity compare to identities by marked full faithfulness. More generally any two pseudo squares out of a selected arrow over the same comma arrow have a unique isomorphism over its identity, by the marked hom equivalence.

For $pv=1_b$, $v:T\to Y$, form in the **marked comma**
$$
 D_v=(v\chi,1_b,1):y\longrightarrow i_Y.
$$
The pseudo square $L D_v$ has upper side $H_v$ and filler $a_v:H_v\chi\cong d_Y v\chi$. Compare it with the pseudo square having upper side $d_Yv$ and identity filler. The unique comparison has upper component $j_v:H_v\cong d_Yv$ with $j_v\chi=a_v$. For any $m:v\chi\Rightarrow w\chi$ over the identity there is a comma modification
$$
 (m,1):D_v\Longrightarrow D_w.
$$
**It need not be invertible.** Marking the square fillers imposes no such condition on this modification. If $t$ is the upper component of its image under $L$, then
$$
 a_w(t\chi)=(d_Ym)a_v,\qquad
 (j_w t j_v^{-1})\chi=d_Ym .
$$
Cancel the equivalence $d_Y$ to obtain a cell $v\Rightarrow w$ over the identity lifting $m$.

For faithfulness factor $D_v=D^0_v D_\chi$, where $D_\chi=(\chi,1,1):y\to i_T$ and $D^0_v=(v,pv,1):i_T\to i_Y$. A cell $b:v\Rightarrow w$ over the identity gives $(b,1)$ between the latter squares. The comparisons of $L D^0_v$ with the square having sides $v,d_Y v c_T$ are natural in $b$ by the modification equation and cancellation of $d_T$. Pasting with $L D_\chi$ gives the comparisons $j_v$ by uniqueness. Hence the procedure on $b\chi$ returns $b$. Equivalently, the upper side of $L D_\chi$ is isomorphic to $d_T$ by marked full faithfulness, so equality after applying $L$ and precomposing with $L D_\chi$ implies equality before that precomposition. This proves FF.

Here are the details for an invertible unit, so no strictification of $p$ is required. Write $Ly=\chi:x_0\to T$, $\eta_y=(i:x\simeq x_0,j:b\simeq pT,\lambda:jf\cong p\chi\,pi)$. Use $D_v=(v\chi,1,1)\eta_y$, $v$ over $1_{pT}$. Use $d_Y=L i_Y$ with source identified by $\eta_{i_Y}$, that is, precompose its arrow by the source equivalence of this unit. In the comparison square to $L i_Y$ the lower side is $i_{Y,0}v\chi$ and the upper side is $d_Yv$. Its $R$-image is identified with $\eta_{i_Y}D_v$ by the unit square. Compare via this identification and unit naturality. The comparison's lower edge is the source identification, which can be absorbed into the filler. The displayed equations then hold after whiskering by $i$ and the indicated source identifications, which are cancellable. In the factorization insert $\eta_{i_T}^{-1}\eta_{i_T}$ between factors if transporting to the selected objects. The same argument works with invertible triangle constraints. Equivalently perform each bijection in the fibre with specified image isomorphism. When $pv=pw=1$ strictly, cancellation of $pd_Y$, an equivalence, gives exactly the identity base cell.

In fact FF works over any fixed $k$, and with a prescribed cell $\beta:pv\to pw$. Use $(v\chi,pv,1)$ and $(m,\beta)$ with $pm=\beta\,p\chi$ in whiskering notation. On the factored side use $(b,\beta)$. Every comparison above still has its indicated image, and cancellation gives $pb=\beta$. Together with essential surjectivity from the marked comparison against $z$ with lower side identity, this proves the **full** hom pullback of §2, now in categories. For essential surjectivity with general unit use lower side $1_{x_0}$ and the prescribed base square composed with $\eta_y$.

### Coherence of the counits

At $z$ let $P$ be the marked counit, viewed in the lax hom over the same comma arrow as $Q=\varepsilon_z$. Write their upper edges $w,v$ and fillers $a,d$ respectively, identifying their lower sides and base data. The hom unit gives $b:w\to v$ with $d(b\chi)=a$. Then $s=(b\chi)a^{-1}$ splits $d$. Lift $sd$ by FF to an endomorphism of $v$ over the identity. This gives an endomorphism of $Q$ over the identity since $dsd=d$. Locality of $Q$ forces that endomorphism to be the identity, so $sd=1$. Now $Q$ is pseudo and the marked comparison gives $P\cong Q$ over the identity. This is the unit comparison by locality. These isomorphisms form a modification on the marked domain. Indeed the two pastings at a marked square have the same $R$-image and common local target $\varepsilon_{z'}L(rV)$, after the unit identifications. This proves the last clause, including naturality.

## 4. Recognizing the strong comparison

Call a 2-cell of $E$ cartesian when it is cartesian for the ordinary functor on the appropriate hom category. For an ordinary functor this means unique factorization through the cell with any specified compatible image. First take $\chi=1_x$, allowed by the equivalence with the chosen lift of the identity. Given $z:x\to Y$ and $\alpha:k\to pz$, the local square $\Phi(1,k,\alpha)$ has filler $d:v\to z$ above $\alpha$. Locality against $(1,w,m)$ with prescribed comparison $(1,\beta)$ says exactly that $m$ factors uniquely through $d$ over $\beta$ whenever $pm=\alpha\beta$. Thus in the normalized case these hom functors are fibrations. For this assertion with strict base arrows one can pass from the chosen identity lift to $1_x$ over the identity using the marked counit at $1_x$ and its inverse over the identity from $L i_x$. The latter is the square with sides $1,d_x$. Their composites compare to identities over identities.

With a general invertible unit the existence assertion here and below is up to the specified endpoint isomorphisms. More precisely the upper side $v$ comes with $pv\cong k$, and the lower side with an isomorphism to $1_x$, which we absorb into $d$. The resulting cell is cartesian over the composite $pv\cong k\to pz$. Indeed take any $\beta:pw\to pv$ in the same test of locality, transporting the comparison by the lower-side identification. The unique factor has image exactly $\beta$. This provides cartesian lifts with identified source image. It does not assert strict isofibration of the hom functors. Stability arguments use the same transport. A cartesian lift over an isomorphic input is compared by the unique map over that isomorphism, invertible by applying the test to its inverse.

The chosen fillers stay cartesian after either whiskering. Precompose the square by the identity-filler square between identities coming from a map into $x$. It is, up to the unit comparisons, $L$ of its image by the marked equivalence. Postcompose by $(1,k',1):z\to k'z$. Naturality of the counit here is invertible by §3, so the result again belongs to the image of $\Phi$. This proves the assertion since cartesian lifts of the same arrow at the same target are isomorphic. In particular a lift with lower side $u$ out of an identity has cartesian filler, by postcomposition from the lift into $zu$ using $(u,1,1):zu\to z$.

For general selected $\chi$ a square is local **iff its filler is cartesian**. Sufficiency follows by factoring $(zs)d_V$ through the proposed filler over the specified base cell whiskered by $p\chi$, then applying the full hom pullback of §3 to lift the result to the upper side. For necessity, take a cartesian lift at $zu$ over the prescribed base filler and use that pullback to present its source as $v\chi$ with the specified $pv$, up to the specified isomorphisms. This produces a local square over the same data. Two local squares over isomorphic data are uniquely isomorphic over that isomorphism. This proof is about universal properties, with no cancellation of a possibly nonmonic 2-cell.

Consequently $L$ takes *every* comma arrow to a square with cartesian filler, since $\varepsilon L$ is the identity up to the triangles. These are exactly the distinguished squares between selected arrows. For two choices $L,L'$, compare them by $\varepsilon L'$ with the units inserted. The components are equivalences by the marked property. At each arrow the naturality cell is invertible because the square of $L'$ transported along the component equivalence is local by the criterion just proved. The unit of $R\dashv\Phi$ is invertible there. Thus the comparison is a pseudonatural equivalence. The same proof for a functor over the base shows that preservation of cocartesian arrows and cartesian 2-cells suffices for strength. It is necessary too. Test on the selected arrows and the distinguished squares between identities. Every cartesian $d:v\to z$ is the filler of such a square with sides $z,v$ from $1_x$ to $1_Y$. This square is isomorphic to the selected lift of its image by locality. This also explains why restricting $r$ to **all** squares between selected arrows tests the wrong property.

For $S=a\downarrow C$, the calculation of §2 works verbatim with directed fillers. A 2-cell $b:(k,\theta)\to(l,\psi)$ satisfies $\theta=\psi(bx)$. The hom projection is a discrete fibration and **every** such cell is cartesian. The canonical $h$ is the upper endpoint of $L(e!,\phi)$. At a slice arrow $(k,\theta):x\to y$ write
$$
 c_k:h(k,\theta)\chi_x\longrightarrow\chi_y
$$
for the square filler. It is cartesian over $\theta$. It is invertible for invertible $\theta$, so by the hom pullback and cancellation $h$ preserves cocartesian arrows. Also
$$
 c_l\,(h(b)\chi_x)=c_k .
$$
Cartesian arrows of an ordinary fibration cancel on this side by their factorization property. Hence $h(b)\chi_x$ is cartesian. The hom pullback reflects cartesianness here. Explicitly, given a factorization problem for $h(b)$, whisker by $\chi_x$, solve there with the prescribed whiskered base cell and lift the answer uniquely by FF with prescribed image. Faithfulness with prescribed image verifies the equation. Thus $h$ is strong. At $\iota$ its lift is equivalent to the identity. This proves the non-posetal step independently of any claim that two opposite cells are inverse. Only marked naturality, functoriality on modifications and transport by equivalences have been used to obtain invertibilities.

## 5. The precise Yoneda statement in the directed model

At points the cocartesian arrows of $S$ are exactly those with invertible $\theta$, by the counit computation. For $W$-families the **marked** image consists exactly of pseudonatural families with pointwise invertible $\theta$. Indeed these conditions allow application of the marked counit, whose comparison has identity naturality and equivalence components. The **lax** image for this projection consists of all families with pointwise invertible $\theta$, by the same computation. To see the difference take $C=D^2$, $a=0$, and $W=I$ selecting the vertical arrow $(1,\alpha)$ in $S$ for the generating $\alpha:f\to g$. Restrict $t$ along $W$. Its filler in $C$ is the identity modification, but its naturality in $S$ projects to $\alpha$. It cannot belong to the marked image even up to equivalence. Equivalence of lax transformations by an invertible modification preserves pseudonaturality.

For strong $h,h'$ and $\rho:h\iota\to h'\iota$ vertical, choose at $x$ the pseudo square
$$
 K_x=(\rho,\kappa_x,d_x:\kappa_x ht_x\cong h't_x\rho)
$$
over $(\rho,1,1)$. Such squares exist by the marked equivalence. In the normalized case a strict representative over $(\rho,1,1)$ can be obtained by transporting the chosen source to $ht_x$ using the marked counit and a pseudo inverse over the identity. For this last transport one needs a representative of the inverse over the identity. The strict hom fibration just proved lifts its base isomorphism, and changing the lower edge by an isomorphism is absorbed into the filler. With a general unit retain the boundary identifications. They can be chosen with $\kappa_\iota=\rho$, $d_\iota=1$. For $k:x\to y$ let $U_k,U'_k$ be the squares of $ht,h't$ along $k$. They are local by strength since $t$ is the family $L_\pi(\iota!,\phi)$. The desired naturality is the unique modification
$$
 U'_k K_x\longrightarrow K_y U_k
$$
over the identity of their common image. Its target is local by the cartesian-filler criterion. Its source is local too, by whiskering stability and invertibility of the filler of $K_x$, so the modification is an isomorphism. This gives precisely $h'k\,\kappa_x\to\kappa_y hk$. For identities, composites, and 2-cells the two pastings into the same local target have the same prescribed image. This proves all three axioms, including compatibility of the $d_x$. At $t_x$ both squares are pseudo and the modification is invertible. With the normalization at $\iota$ its upper component is $d_x^{-1}$, by the modification equation. Thus the square is the inverse of actual naturality there. Conversely any transformation pseudo at $t$ supplies these $K_x$ by inverse naturality. The modification equation for $k$ follows from its axiom at the slice 2-cell $kt_x\to t_y$.

For $m:\rho\to\rho'$ over the identity take the unique modifications $K_x\to K'_x$ over $(m,1)$. Their compatibility follows by the same locality at $K'_y U_k$. Every modification restricting to $m$ has these components by its axiom at $t_x$. Thus evaluation gives an equivalence of categories on the indicated transformations and **all** their vertical modifications. It reflects equivalences by lifting the inverse and comparing composites. This is the entire nontrivial range of the 3-dimensional model. It also proves uniqueness of the comparison up to the specified boundary, without inverting interchange between two arbitrary directed factors.

## 6. Scope of the formal hypotheses

For strict internal versions the exact condition for the two representability prescriptions to coexist is the collapse in §1, given the lax cotensors. For a directed theory use different objects of families as in §5. The pointwise proof uses that a pseudonatural transformation with equivalence components is an equivalence. Component quasi-inverses acquire their pseudonaturality isomorphisms by conjugating the inverse squares with the units and counits. The equations follow by cancelling those equivalences. An abstract ambient category without such a detection principle cannot simply import this pointwise step. No conclusion about arbitrary higher transfor dimensions follows just by calling a 3-category a truncation. The higher argument uses additional structure and is given separately.
