# Deriving (EQ-pt) by lifting over the upper end of an interval

**Result.** I get (EQ-pt) from the remaining rules of $K_A$, without SUB. This is a paper derivation at the level of the fibration schemes. It also gives (EF) in the terminology of round six. The main step is §3. It uses the pseudo arrow in (CF-1) of a **pullback of the fully faithful map**. The universal contraction of a lax coslice need never be made pseudo.

Let $v:J\to W$ be fully faithful, meaning that

$$
 [I,J]\longrightarrow (J\times J)\times_{W\times W}[I,W]
 \tag{FF}
$$

is invertible, with the **lax** cotensor. Suppose given $j(w):\top\to J$ and $v j(w)\simeq w$ in the context of a fresh $w:\top\to W$. The aim is inverse evidence for $v$ in the original context. Write $I=D^1$, and use pseudo pullbacks and pseudo pushouts unless a marking is specified. Every displayed identification includes its invertible comparison.

Here is the proof in brief. To lift $k:A\to W$ when $A$ lies over the interval and $k$ lifts on the two ends, set $M=A\times_W J$. To make $M\to A$ cocartesian, consider a **pseudo** arrow from a lifted map to a map $y:B\to A$. Keep the lifted start on all of $B$ and attach this arrow only over the part where $y$ lands in the upper end. The diagonal into that partial cylinder gives a new lift. It agrees with $y$ up to equivalence if the lower end of $A$ is groupoidal. This suffices for the suspension argument of *K-cores by homs*, §3, since its lower end is the object of **pseudo** arrows between fixed poles.

## 1. Independent inputs

### 1.1 Point detection for a pseudo arrow

Only the following dimension-one instance is required. For a product family $a:B\times I\to Y$, if $a_b$ is invertible at a generic point $b$ of $B$, the associated cell between maps is invertible. Here is a derivation that does not call the (INV-pt) lemma in Chapter 3.

Use $Y\to\top$ as a cocartesian fibration. The lifts over the identity are identities. At the hom stages this is again the map to the terminal object in the parameter slice, with the variance exchanged. Thus a component is distinguished precisely when invertible, by the identity-lift comparison. More explicitly the pseudo arrow comparison here is source evaluation. Its left adjoint is the identity-arrow inclusion. Its counit at $f$ is the square from $1_{s f}$ to $f$ given by the minimum connection, and the triangle at an identity is the identity up to unitors. The same recipe and its dual on homs give the terminal-base certificate. Whiskering preserves equivalences.

Apply (tr-lift) over the identity of $\top$, with parameter $B$ and the two ends of $a$. Write $l$ for the chosen transport arrow out of the first end. Both $1_{a_0}$ and $a$ are distinguished families.

* For $a$ the components are distinguished by the given point evidence.
* The naturality cells at **all** positive cells are invertible by the product comparison, hence distinguished in the hom tower. This is the same check as in (tr-ps) of Chapter 9, §9.2. In the recursive property scheme the positive part uses the mixed-cell mark of a product, pulled back to the relevant hom, and the identity-lift test there. It does not recurse on the assertion that $a$ is invertible.

By (tr-cc) the two vertical factors $d_0,d_1$ in $d_0l\simeq1_{a_0}$ and $d_1l\simeq a$ are invertible. The first comparison makes $l$ invertible and the second makes $a$ invertible. The proof also applies to a cell given with a factorisation through the product. Without the naturality check the second application of (tr-cc) would be invalid. In the eight-item formulation this particular point test is already in item 6.

### 1.2 Full faithfulness and parameters

We use these consequences of (FF).

* Full faithfulness is stable under pullback. Once lifts of both ends are given, the inverse of (FF) lifts a family of arrows uniquely up to contractible choice, including all comparisons. Iteration with fixed boundaries does the same for higher cells, using $D^{n+1}=\Sigma D^n$.
* Such a map is monic. In the kernel pair the universal equivalence of the two images lifts by (FF), as do its inverse and cancellations. This identifies the two projections compatibly with the given path and contracts the kernel pair onto the diagonal. The argument also gives reflection of invertibility for cells with lifted boundary. Equivalently lift the collapse data and use monicity to compare with the given cell.
* For **pseudo** arrows with lifted ends the conclusion still holds. First lift the underlying lax arrow. Each mixed comparison of the lift has invertible image, so is invertible by reflection. Concretely one can apply (MIX-intro) with arbitrary parameters, reflecting the square after currying. The product factorisation is unique, and agrees with the original after projection. In particular the marked arrow comparison is the pullback of the two-end map, just as for (FF).

For the mixed-square point in the last assertion, reflection at an inner slot can be seen directly. In the curried object, a cell with invertible image factors there through collapse. Take its source face as the collapsed map upstairs. The comparison downstairs is an equivalence of maps on the entire tensor, so monicity lifts it between the two given maps upstairs. The cancellation or collapse criterion gives the required mark. This argument never changes the order of the tensor factors.

A lift of a generic point through $v$ supplies a lift of every $U\to W$ with $U$ groupoidal. Apply (G-abs) to sections of $U\times_W J\to U$. We only need the section, with its triangle. In round six the lifts with such parameters are hypotheses.

### 1.3 The interval and its partial cylinders

For $c:B\to I$ write $B_i$ for its end fibres. The endpoints are fully faithful and disjoint, with no arrow from 1 to 0. The parallel-cell contraction for $I$ uses the two pseudo projections of the minimum, which agree on the diagonal. A reverse arrow over a parameter $T$ transports the point to the empty fibre in the family $\varnothing\to\top$ over $I$, hence forces $T$ initial.

One may test an invertibility predicate on a generic point of $I$ at its two vertices. Form FULL on that predicate, lift the vertices, then lift the generating arrow by FULL-lift. The resulting section up to equivalence gives the mark at a generic point by FULL-mark at points and conjugation. For example the map

$$
  (\top_b\times_I\top_0)\amalg(\top_b\times_I\top_1)\longrightarrow\top
  \tag{1}
$$

is invertible for a variable $b:\top\to I$. At either endpoint one summand is terminal and the other initial, by disjointness and monicity. This is a decomposition of the **parameter**. No selection of a syntactic endpoint for $b$ is necessary.

Here are the interval calculations used below. Let $Y^\triangleleft\to I$ be the cartesian family with transition $Y\to\top$, so the fibre at 1 is $Y$. Then

$$
 \operatorname{Map}_{/I}(B,Y^\triangleleft)
       \simeq \operatorname{Map}(B_1,Y).
 \tag{2}
$$

For $\star=\times$ or $\otimes$, $h:B\star I\to I$ with ends $h_0,h_1$, put $D=(B,h_1)_1$, $C=(B,h_0)_1$. There is an inclusion $C\to D$. The fibre formula is

$$
 (B\star I)_1 \simeq D\amalg_{C\times\{1\}}(C\star I).
 \tag{3}
$$

On the right $D$ is at time **1**. The dual for the 0-fibre attaches at time **0**. We detail the derivation in §5. We need a separate formula for the relation $t\le c(b)$.

$$
 T_c:=B\times_{c,I,\mathrm{cod}}[I,I]
       \simeq B\amalg_{B_1\times\{0\}}(B_1\times I).
 \tag{4}
$$

The $B$ piece takes $t=0$. The other piece allows all $t$ over $c=1$. There is a map $T_c\to B\times I$ by the projection and domain, and a diagonal $\delta:B\to T_c$ given by $1_{c(b)}$. Their composite is $(1_B,c)$. The formula is for a general $B$, including a $B$ with noninvertible cells in every dimension.

## 2. A fully faithful cocartesian map with point lifts is invertible

We need the detection direction of Theorem 1 in *Can (EQ-pt) be derived?*. Here is a finite proof to specify exactly which point test it uses. Suppose $m:M\to A$ is fully faithful, lifts generic points, and has a cocartesian structure. Form

$$
 P=(A\otimes I)\amalg_{M\otimes I}M,
$$

with projection on the second leg. Its two maps $a_0,a_1:A\to P$ are joined by the cylinder cell $\gamma$. Over $M$ the whole cell is equivalent to a constant one. We first show $\gamma$ invertible.

For (MIX-intro) on $A\mid I$ use (GLB-Σ) on the left parameter $X$. Every $X\to A$ lifts when $X=U$ is groupoidal by §1.2. Every $U\otimes\Sigma C\to A$ also lifts. Its two poles lift over $U$, and the intervening family on $(U\otimes C)\otimes I$ lifts by (FF), with the specified collapsed ends. Thus for either $X$, every $X\otimes I\to A$ lifts by another application of (FF). For any right test $I\otimes Y\to I$ the tested square of $\gamma$ is now the one over $M$, invertible by the collapse there. This gives the product factorisation. The components of $\gamma$ at generic points are invertible by the same collapse. Apply §1.1. In the eight-item language use the globe version of item 3 and item 6.

Now glue over $A\otimes I$ by lax DESC₀ with ends $m$ and $1_A$ and transition $m$ over $A$. Over $M\otimes I$ this is equivalent as a fibration to the constant cylinder on $1_M$, since $M\times_A M\to M$ is an equivalence and the restricted transition is that projection. DESC₁ applies to the equivalence of data. Glue with $1_M$ over the pseudo pushout defining $P$. Pulling the resulting fibration back along $a_0\simeq a_1$ identifies $m$ with $1_A$ over $A$. This proves the claim. It uses only the existence of the equivalence of the two legs, with no assertion that arbitrary maps of fibrations are detected by their point fibres.

## 3. The missing extension (SEG)

Suppose $p:A\to I$ has **groupoidal lower fibre** $A_0$, with no restriction on $A_1$ or the crossing homs. Let $k:A\to W$ have specified lifts through $v$ on $A_0,A_1$. We claim it lifts on $A$.

Put $m:M=A\times_W J\to A$. It is fully faithful, monic, and an equivalence on both ends. It lifts generic points by substitution into the point premise for $v$. We construct (CF-1) for $m$. In fact the comparison

$$
 r_m:[I,M]^\natural\longrightarrow B:=M\times_{A,\mathrm{src}}[I,A]^\natural
 \tag{5}
$$

is an equivalence. Here $\natural$ is the pseudo cotensor, whose arrows in context $B$ are maps out of $B\times I$.

On $B$ write $x:B\to M$, $y:B\to A$ and $\alpha:B\times I\to A$ for the universal data, with $\alpha_0\simeq mx$, $\alpha_1\simeq y$. Take $c=py$. **The cut is taken at the target.**

1. On $B_1$, the target $y$ lifts by the upper-end hypothesis. The start already lifts on all of $B$. Thus $\alpha|_{B_1\times I}$ lifts by pseudo full faithfulness, with its start identified with $x|_{B_1}$.
2. Glue $x$ on $B$ to this lifted cylinder along $B_1\times\{0\}$. By (4) this gives $u:T_c\to M$ with $mu\simeq\alpha|_{T_c}$, including the specified comparison on the overlap. Set $z=u\delta$. Then $mz\simeq\alpha(1_B,c)$.
3. There is a **pseudo** comparison $\alpha(1_B,c)\Rightarrow y$ given by
   $$
             (b,t)\longmapsto\alpha(b,\max(c(b),t)).
   $$
   At the upper end it is an identity. At the lower end it is $\alpha$ itself, and both ends and the arrow lie in $A_0$. Indeed its projection to $I$ ends at 0, so by the interval calculation the projection is constant at 0. Thus this comparison is invertible at the lower end as well. To read this at a generic point $b$, use (1) at $c(b)$ and the two coproduct inclusions. By §1.1 the comparison on all of $B$ is invertible.
4. We have the missing target lift $z$ with $mz\simeq y$. With $x,z$ as ends, pseudo full faithfulness lifts the **original** $\alpha$ on $B\times I$. This gives a section of (5). The other cancellation follows because (5) is monic, being the pullback of $m$ along the target by pseudo full faithfulness.

The inverse of (5) has the required adjunction with invertible unit, pseudo counit and triangle by the adjoint equivalence construction. All fibred hom maps of $m$ are equivalences by (FF) at the generic pair, with their subsequent hom maps equivalences as well. This gives (CF-hom) and (CF-wh), since all cells in an equivalence over its base are universal. Section 2 applies, giving $M\simeq A$. Its inverse followed by $M\to J$ is the desired lift of $k$.

This proves (SEG) with one groupoidal end. The step that permits arbitrary crossing cells is the use of a product **before** evaluating at $c$. The input to (5) already has this product. The argument uses no invertibility of the arrow over the upper end. It is the time remaining after the cut that is constant there. Replacing it by a radial cell defined only on a Gray tensor would invalidate Step 3.

## 4. From (SEG) to arbitrary $W$

We spell out the suspension reduction, including the two different arrow objects that occur in it.

Let $S=\Sigma W$, with poles $s,t$, projection $q:S\to I$, and defining cell $\phi:W\otimes I\to S$. The fibres of $q$ are the two terminal poles. Indeed taking an end preserves pseudo pushouts by (2) and its dual, and (3) gives $(W\otimes I)_i\simeq W$ over the standard time projection. Thus each pole is fully faithful as well.

Glue a cocartesian fibration $P\to S$ by DESC₀ with fibres $\top,W$ and transport along $\phi$ the identity map $W\to W$. Explicitly, over $W\otimes I$ the two families over $W$ are $1_W$ and $W\times W\to W$, with transition the diagonal. Glue the ends to the stipulated pole fibres by pseudo descent. This is the fibration used to prove the suspension hom formula. We need only its specified transport, so no identification of an arbitrary two-point object with its suspension is involved.

The map $P\to I$ gives a canonical $P\to W^\triangleleft$ by (2) at $P_1\simeq W$. Put

$$
                  E=P\times_{W^\triangleleft}J^\triangleleft,
       \qquad i:E\to P,\qquad p_E:E\to S.
 \tag{6}
$$

A map $f:D\to P$ lifts to $E$ precisely by giving a lift to $J$ of the restriction $D_1\to W$, where the colour on $D$ comes from $f$. This is (2) and the pullback. In particular $i$ is monic, with end maps $1_\top,v$. It is fully faithful. For a lax family $D\otimes I\to P$ with lifted ends, (3) gives its upper part as the upper part of the target plus the cylinder on the upper part of the source, attached at time 1. The first piece already lifts. The cylinder lifts by (FF) for $v$, with both prescribed ends. They agree at the seam and the lift is essentially unique. This is (FF) for $i$ at the universal parameter.

It remains to check that $p_E$ is cocartesian. The hom and whiskering clauses restrict from $P\to S$ by full faithfulness at the generic pair. For the pseudo arrow clause take

$$
              K=E\times_{S,\mathrm{src}}[I,S]^\natural .
$$

Start at the given object of $E$, apply $i$, and take the chosen lift in $P$ of the indicated pseudo arrow in $S$. Write $l:K\to P$ for its target. We need $l$ to lift through $i$. By (6) it suffices to lift the map

$$
                  k:A=K_{\text{target }t}\longrightarrow W
$$

induced by $l$. Give $A$ its **source** colour.

* At source $t$, the base arrow is an identity up to equivalence, uniformly since the pole is fully faithful. Thus $A_1\simeq J$, and $k$ there is $v$ up to the identity-transport comparison.
* At source $s$, the starting fibre is terminal, so $A_0$ is the fibre of $[I,S]^\natural$ at $(s,t)$. This object is groupoidal. A cell in this fibre has constant endpoint cells. Its principal mixed comparison is invertible by the product mark. Equivalently apply the marked-residual endpoint test of *Objects over an arrow*, §8, Lemma 3, to its universal arrow and then the pullback lift test. That lemma and its mixed-mark transport are independent of (EQ-pt). Thus $k|_{A_0}$ lifts by (G-abs) and the given point premise.

Section 3 now gives $A\to J$ over $W$. This is exactly the datum needed for the target lift of $l$ on **all** of $K$. The chosen pseudo lift arrow itself lifts by pseudo full faithfulness of $i$.

For clarity about the adjunction, in the pseudo arrow comparison for $P$ restrict the input comma to starts in $E$ and the arrow object to arrows with both ends in $E$, retaining the comparisons. The left adjoint carries the former into the latter by the preceding construction. The right adjoint carries the latter into the former by projection. Both inclusions are fully faithful. For the arrow object, a test family with shape $(D\otimes I)\times I$ has lifted ends in the outer variable. Lift the two time faces first by (FF) for $i$, then the pseudo time family by the pseudo version of (FF). The same argument for the comma needs only the start. Hence the unit, counit and triangle restrict by full faithfulness, with the pseudo comparisons retained. This proves (CF-1) and exhibits $i$ as preserving the chosen lifts, also in the hom tower.

Finally apply (FIB-tr) to $p_E$ along the **lax** $\phi$. The initial fibre is terminal and the final fibre is $J$, giving $a:W\to J$. The comparison (tr-map) for $i$ is invertible by (tr-cc), since $i$ preserves distinguished families. Consequently

$$
                  va\simeq\operatorname{tr}^{P}_{\phi}\simeq 1_W .
$$

Monicity gives $av\simeq1_J$. These are the inverse and both cancellations for $v$. In evidence syntax, feed $a$ on both sides of inv-intro, orienting the two invertible comparisons by DES as required. The variable $w$ was discharged by (G-abs) or instantiated at an existing point. All constructions use complete input evidence, without a recursive invocation of this argument inside an evidence premise. No induction on the height of $W$ occurs.

## 5. Verification of the interval calculations

Here are details of the finite inputs to §§1–4. In particular, the pushout in (4) cannot be inferred just by pulling a colimit back along an arbitrary $c$.

**Extension at 1, formula (2).** Use cartesian DESC₀ for the transition $Y\to\top$. The free cartesian family $I\downarrow c$ on $c:B\to I$ has fibres $B,B_1$, with transition the inclusion $B_1\to B$. This follows from the interval hom calculation with arbitrary parameters. Preserving maps from it to $Y^\triangleleft$ are exactly maps $B_1\to Y$ by cartesian DESC₁, since the comparison at the other end has terminal target.

For this use of freeness, extend $f:B\to Y^\triangleleft$ over $c$ by pulling $f(b)$ back along $i\to c(b)$ using cartesian transport. The unit is transport along identities. The composition comparison gives preservation of lifts, and the higher lift tests over $I$ are automatic since its homs are relatively groupoidal and lifts of equivalences are equivalences. For uniqueness use the universal arrow from $(i,b,i\to c(b))$ to $(c(b),b,1)$ in the free family. It is a distinguished family, by the identity filler and the fixed $B$ side of the comma lift. A preserving map takes it to a distinguished family, so (tr-lift) and (tr-cc) identify the map with the extension of its restriction. All comparisons are given on the universal parameter. This is the part of directed Yoneda used here. In round six it is included in item 8.

**End of a cylinder, formula (3).** This is the dual of formula (1) in *The source variable by fibrewise localisation*, §2. We recall the calculation because the Gray version matters for full faithfulness in (6). By (2), maps from the left side into $Y$ are lifts of $h$ into $F=Y^\triangleleft$. A lift consists of a lift of $h_1$ and a vertical $\star$-arrow over $h_0$ ending at its cartesian transport along $h$. For the lax arrow this is (tr-lift) with its higher comparisons. For the pseudo arrow it is the marked adjunction. Equivalently a lift $f$ has vertical part at time $t$ obtained by pulling $f_t$ back along $h_{0t}$. The inverse pastes the vertical arrow and the cartesian lift. The triangle uses successive segments of time. These have the usual minimum and maximum formulas on the time coordinates before tensoring by $B$.

The vertical arrow object $I\times_{[I,I]_\star}[I,F]_\star$ (pullback along constants, with the cotensor corresponding to $\star$) is the cartesian family with fibres $\top,[I,Y]_\star$. To see the family assertion, pull a base arrow back along the projection $X\star I\to X$ and apply cartesian transport to the vertical diagram. The unit and successive-transport comparisons pull back as well. These operations give (CF-1) by suffix lifts. Explicitly, for a pseudo arrow $f$ of vertical diagrams over $a$, the unit square at times $r,t$ is obtained by pulling $f_{\max(r,t)}$ back along $a_{t,\max(r,t)}$. At $r=0$ it is $f$, at $r=1$ it is the suffix lift, and on suffix lifts the triangle is the successive-transport comparison. The time coordinates for this square use products. As above the hom and whiskering clauses over $I$ reduce to lifts of equivalences. The two vertex fibres now identify the family by DESC over $I$.

Thus the endpoint datum is $D\to Y$, and the vertical datum by (2) is $C\star I\to Y$. Its end at 1 is the restriction of the first datum, since $h$ restricted over $C$ is constant at 1. The identification is restriction along the displayed pieces of (3), and proves the formula by the mapping property. No general density test on the cylinder is being used.

**Partial cylinder, formula (4).** Here is a direct argument independent of colimits on total spaces of fibrations. Write $D=[I,Y]^\natural$. The inclusion $j:T_c\to B\times I$ has a retraction

$$
       r(b,t)=(b,\min(c(b),t)\to c(b)).
$$

Indeed on $t\le c(b)$ the minimum is $t$, coherently by thinness of $I$. We calculate maps out of this retract by a **cartesian** family over $I$.

For a colour $d$ write $R_d f$ for the arrow $t\mapsto f(\min(d,t))$. There is a pseudo comparison $\rho_d f:R_d f\to f$ induced by $\min(d,t)\le t$. Define

$$
 V=\operatorname{Full}\big(I\times D\,;\ (d,f).\ \rho_d f\ \mathrm{inv}\big).
$$

Here $\rho_d f$ is an arrow of $D$, and the defining operations use product time throughout. The laws $R_dR_e\simeq R_d$ for $d\le e$ and $R_d\rho_e\simeq1$ under the same condition follow from the interval equations. Also $\rho_d R_d\simeq1$.

Maps $T_c\to Y$ are equivalent to maps $B\to V$ over $I$. Precompose by $r$ and curry, obtaining a family fixed by $R_c$ with identity comparison. Conversely uncurry and restrict along $j$. The first cancellation is $rj\simeq1$. The other is $\rho_c f$, invertible **as a family** by §1.1 applied in $D$ to its pointwise mark from FULL. It lifts through FULL with the same mark. These constructions give the comparisons on the universal diagrams and are natural under precomposition and postcomposition. In particular there is no assumption that all maps into a point-defined FULL have their body marked at maps.

We verify the cartesian structure on $V\to I$. Over $d\le e$ with target $(e,f)$ take source $(d,R_d f)$ and arrow $\rho_d f$. It belongs to $V$ by idempotence and fullness. For the pseudo arrow comparison, an input arrow has second component $a:g\to f$ with $g$ fixed at $d$ and $f$ fixed at $e$. The unit square from this arrow to the lift has target side identity and source side

$$
                  g\xrightarrow{(\rho_d g)^{-1}}R_d g
                         \xrightarrow{R_d a} R_d f .
$$

The comparison is the naturality of $\rho_d$ on a product square, followed by cancellation. Here $a$ is taken on the universal **pseudo** arrow object. The inverse of $\rho_d g$ is available there by exactly the same §1.1 argument on its parameter. Thus the formula gives a pseudo square in families. In more detail, before inverting $\rho_d g$ the two time coordinates for the naturality square are product coordinates, including with the parameter. Inverting a pseudo equivalence keeps this property by the inverse mark. The counit of the right-adjoint comparison is the identity on the specified target and base arrow up to unitors. On the chosen lift the unit reduces to identities by $R_d\rho_d\simeq1\simeq\rho_d R_d$, giving the triangle. This is (CF-1) in the cartesian variance. The higher clauses over $I$ again use lifts of equivalences. In detail the first relative hom base is a proposition over its pair parameter, by the parallel-cell contraction. Its vertical arrows and those of all subsequent hom bases are equivalences. The comparison for lifting such arrows is an equivalence by taking the identity at the given end and using the base equivalence in the triangle. The distinguished vertical cells are then precisely the invertible ones, which are preserved by whiskering. In all these calculations an arrow between retained endpoints and the pseudo comparisons between such arrows restrict through FULL by fullness, or by applying FULL-uni to the product diagrams using (1) for each time coordinate.

The fibre at 1 is $D$. The fibre at 0 is equivalent by source evaluation to $Y$, with inverse the constant arrows and cancellation given by $\rho_0$. Transport from 1 to 0 is source evaluation. Apply the same free cartesian family $I\downarrow c$ as in (2). Descent identifies maps $B\to V$ over $I$ with a map $B\to Y$, a map $B_1\to D$, and an invertible comparison on $B_1$ between the first map and the source of the second. Under the retract calculation these are precisely restriction at $t=0$ and restriction over $B_1$ with their common edge. This is the mapping property of (4), including its attaching maps. Taking the two universal maps in this calculation gives the inverse and cancellations of the canonical pushout comparison. The checks $c=0$ and $c=1$ give $B$ and $B\times I$ respectively.

## 6. Dependency and scope

* In $K_A$ the point premise is used under (G-abs) for groupoidal parameters. The only point-to-family invertibility step needed before the conclusion is the product-arrow case in §1.1, by (tr-cc). No use is made of the general inner-gap theorem proved via (EQ-pt). The mixed test in §2 uses (GLB-Σ) for (MIX-intro), with no generic dimension recursion. The interval argument uses FULL at points only. The marked-residual endpoint test used in §4 has a proof via the independent mixed-mark lemmas. No k-core construction or unrestricted collage rule enters.
* At the last step it matters that descent supplies transport along the **whole** lax family on $W$. Merely having pointwise lifts, or descent at pseudo colimits alone, would not give $W\to J$. Conversely, at Step 3 of §3 the arrow must be pseudo. These two uses of the interval have different hypotheses.
* This also answers the hom-closure question in the latest independence review. Apply the result to the fully faithful point image of an arbitrary hom object. The argument did not require a presentation of $W$, so it applies to that object as it stands.
* In the eight-item version use the point test and the mixed test of items 6 and 3, the given lifts with groupoidal parameters, and the free families of item 8. The pseudo fixed-end arrow object is groupoidal by the same square test, or by identifying it with the core of the lax hom. Thus the argument yields (EF) without a dimension bound. In particular it settles both two-point cases in round six, and gives the finite-level density implications by the hom induction in that question. For a general mono receiving all globes, unbounded density would still require passing from that premise to (FF) without a finite induction. I make no claim of that step.
* This is a proposed admissibility proof, using the schemes of the current specification at paper level. There is no use of the evidence head being eliminated, including in the detection lemma. The proof has not been checked as a raw kernel term. A review can concentrate on the two applications of (tr-cc) over the terminal base in §1.1, the attachment at time 0 in (4), and the restriction of (CF-1) in §4. The specification is unchanged.

## References at the version checked

- Chapter 3, §§3.3 and 3.9, for the proposed elimination and (GLB-Σ)
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/spec/03-invertibility-markings.md>
- Chapter 6, §§6.8–6.10, for FULL, the groupoid datum and (G-abs)
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/spec/06-limits-representables.md>
- Chapter 8, §8.1, for (MIX-intro) and the product comparison
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/spec/08-closed-structure.md>
- Chapter 9, §9.2, for the distinguished-family scheme, (tr-cc), (tr-ps), (tr-map), and DESC in both variances
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/spec/09-ordinary-math.md>
- *Can (EQ-pt) be derived?*, §1, for the arrow comparison reduction
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/eq-pt-derivability.md>
- *Second reading of Theorem 1*, precisions P1–P4
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/reviews/eq-pt-derivability-theorem1-check-2026-12-22.md>
- *K-cores by homs*, §3, Steps 2–3, for the proposed fibration, partial cylinder and (SEG)
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/k-core-by-homs.md>
- *Check of density at infinity-one*, §§1 and 5, for the mixed source problem and the attaching end in (4)
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/reviews/density-infinity-one-check-2026-12-22.md>
- *The source variable by fibrewise localisation*, §2, for the cylinder calculation (3)
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/conjectures/answered/truncation-from-homs-at-points-source-variable-2026-12-22.md>
- *Objects over an arrow*, §4, Proposition 2 and §8, Lemmas 1–3, for monicity, the suspension family and marked-residual test
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/collage-rule.md>
- *Check of the groupoid core without SUB*, §§2–3 and 6, for the independent mixed-mark argument
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/reviews/core-without-sub-check-2026-12-22.md>
- *Check of Collage in the kernel without SUB*, first point, for the interval test with FULL
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/reviews/collage-without-sub-check-2026-12-22.md>
- *Check of (EQ-pt) independence*, §§4–5, for the hom-closure question
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/reviews/eq-pt-independence-check-2026-12-22.md>
- *Do groupoid-parametrised globes detect equivalences?*, items 1–8 and the finite-level reduction
  <https://github.com/AHartNtkn/CaTTExp/blob/a53dcdf837e651166d7989b5b17742e212b422a4/notes/conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md>
