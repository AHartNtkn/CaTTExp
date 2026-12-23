# Collage in the kernel without SUB

**Yes for the current kernel.** Keep (EQ-pt) of Chapter 3, §3.3, as in the merged specification of $K_A$. Then for every $p:Z\to I$ the canonical comparison from the collage of its ends and crossing arrows to $Z$ is invertible. The proof below needs neither SUB nor a construction of any core. It uses (EQ-pt) once, at that comparison. The two premises can be constructed separately.

This is a hand derivation at the level of the kernel's fibration and descent schemes. It elaborates *Objects over an arrow*, §§3–4. Two useful changes are to descend in the source variable over the **presented collage**, and to use FULL on **the interval** for the point premise. In particular we need no theorem identifying the points of a Gray tensor and no assumption about decomposing an open term by inspection. The list of eight items in round six omits (EQ-pt). The last inference below is additional to that list.

## 1. The point premise, independently of the hom calculation

Write $I=D^1$ with ends $0,1$ and generator $d$. For a point $b:\top\to I$ set

$$
 B_i(b)=\top_b\times_I\top_i,\qquad
 c(b):B_0(b)\amalg B_1(b)\longrightarrow\top .
$$

The pullbacks use invertible comparisons. We claim **$c(b)$ is inv in the context of a free $b$**.

Here are the endpoint facts used in the proof. The hom objects of $I$ at $(0,0),(0,1),(1,1)$ are terminal, also with arbitrary parameters. For the parallel-cell calculation use the meet on $I$ with pseudo projections, obtained by interval recursion (the two rows are constant zero and the identity, with the unitor square). On the diagonal both projections are inverse to the same idempotence comparison. At a pair of parallel cells their naturality therefore compares the meet with either cell along the same invertible boundary. This works also on higher cells, giving the contraction with the indicated identity or generator. See *Truncation of initial models*, §5.2. In particular each endpoint is monic. To exclude a reverse arrow glue the cocartesian family $\varnothing\to\top$ over $d$ by DESC₀. Transport along a family $1\Rightarrow 0$ over $T$ gives $T\to\varnothing$ by (FIB-tr). The initial object is strict since $T\times\varnothing$ is initial and such a map makes $T$ a retract of it. This also excludes an equivalence of the two ends.

Thus $c(0)$ and $c(1)$ are invertible, by the two coproduct unit laws. Form

$$
 F=\operatorname{Full}(I\,;\ b.\ c(b)\ \mathrm{inv}),\qquad l:F\to I .
$$

Both endpoints lift by FULL-uni (the extra variable of type $\top\to\top$ is contractible). Conjugate $d$ by the endpoint comparisons and apply FULL-lift. The lifted edge gives $r:I\to F$ with $lr\simeq 1_I$ by the interval universal property, using the specified comparison on the edge. Now FULL-mark **at points** gives the mark on $c(lrb)$. Transport it to $c(b)$ along the comparison. Concretely, pasting the path $lrb\simeq b$ into the two pullbacks gives equivalences over $\top$, hence an equivalence on the coproduct. This proves the claim. FULL is used here with a map as its body and a single invertibility test.

In fact, let $q:J\to Z$ be any map equipped with $i_j:Z_j\to J$ and $qi_j\simeq z_j$ for the endpoint inclusions $z_j:Z_j\to Z$. For a fresh $w:\top\to Z$ put $b=pw$. The comparison defining $B_j(b)$ gives $w_j:B_j(b)\to Z_j$ with $z_jw_j\simeq w!$. Define

$$
 \widehat w=[i_0w_0,i_1w_1]\,c(b)^{-1}.
$$

The two comparisons $qi_jw_j\simeq w!$ copair to $q[i_0w_0,i_1w_1]\simeq w c(b)$. Whisker with the inverse and cancel to obtain $e_w:q\widehat w\simeq w$. All inverses here can be taken by DES. This is a single term in the required context, stable under substitution. In particular there is no map $I\to\top\amalg\top$ distinguishing its endpoints in the construction.

## 2. The object to compare

Use the **lax** arrow object and write $L=Z_0$, $R=Z_1$,

$$
 H=L\times_Z[I,Z]\times_ZR,\qquad
 Q_s=[I,L]\times_{t,L,s}H,\qquad Q_t=H\times_{t,R,s}[I,R].
$$

Here $s,t$ denote source and target wherever defined. A crossing $u:x\to y$ has $x$ in $L$ and $y$ in $R$. For $a:x'\to x$ and $b:y\to y'$ we have the canonical squares $ua\to u$ and $u\to bu$ with identity comparison up to the unit and composition laws. They are families over the two displayed objects. We use the square convention with filler $bu\Rightarrow u'a$.

Take the partially lax colimit $K^0$ of $L\leftarrow H\to R$ with first leg pseudo and second lax. Eliminating the pseudo leg gives the two inclusions and a cell $\lambda:i_0s\Rightarrow i_1t$ over $H$. Equivalently attach $H\otimes I$ at its two ends to $L$ and $R$. Take the naturality squares of $\lambda$ at the two canonical families above. Their fillers compare

$$
 \lambda_{ua}\ \text{with}\ \lambda_u\,i_0a,
 \qquad i_1b\,\lambda_u\ \text{with}\ \lambda_{bu}.
$$

Form $K$ by two pseudo pushouts along $Q\otimes D^2\to Q\otimes D^2_{\mathrm{inv}}$ at these **entire** fillers, for $Q=Q_s,Q_t$. The marked disk inverts its top cell and is equivalent to $I$ by collapse, with either edge as inverse. We continue to write $i_j,\lambda$ for the images in $K$. All the constructions lie over $I$, with a crossing over $d$. The endpoint inclusions in $Z$ and evaluation of $H$ give

$$
                         \kappa:K\longrightarrow Z .
$$

The required marks in $Z$ are the identity fillers of the canonical squares, including their family coherences. Section 1 already supplies the point premise for $\kappa$. The proof of full faithfulness can proceed directly from this presentation.

## 3. Two calculations with lax commas

We give details since a pointwise check on lift arrows would miss higher cells. We use the variable-source comma calculation in *Outgoing lax commas with a variable source*, §1. Here is the scheme argument and the extra preservation step used below.

For $u:P\to C$, $v:B\to C$ set $D(u,v)=(P\times B)\times_{C^2}[I,C]$. Its projection to $B$ is cocartesian. A lift postcomposes the displayed arrow by $v(b)$, holding its $P$-end fixed. The projection to $P$ is cartesian with the dual prescription. In the pseudo comma adjunction for the first assertion, the lift uses prefixes of the base arrow. On an arrow $(p_t,b_t,f_t)$ the counit square has value

$$
 (p_m,b_t,v(b_{m t}) f_m),\qquad m=\min(s,t).
$$

The segment from $m$ to $t$ uses $z\mapsto\min(t,\max(s,z))$. These time variables use products. The unit and triangle are the unit and successive-prefix comparisons. The counit is pseudo. Its component at a square is invertible exactly when the off-base side and filler are invertible, by the pullback and lax square tests. The suffix calculation exchanges the legs.

For $h=(p,r,f)$, $h'=(p',r',f')$, the fibred hom is the comma of

$$
 B(r,r')\xrightarrow{\,v(-)f\,}C(up,vr')
 \xleftarrow{\,f'u(-)\,}P(p,p').
 \tag{1}
$$

Indeed the walking lax square with $f,f'$ fixed has the two side arrows and precisely an arrow between these two composites in the indicated hom. Tensoring that presentation on the left by the parameter proves the relative formula, with all products over the parameter. The projection to the first input is now cartesian. This gives the two mutually recursive hom clauses with the legs exchanged. Whiskering pastes a fixed square on one side. On the next hom its adjustment is interchange of the fixed filler with the varying side, invertible by composition on the **product** of composable homs. The same operation in (1) gives the next whiskering clause. Thus the recursion uses the comma formula again at the hom, with no condition of invertibility on the fixed filler. Maps induced by a map of such diagrams with invertible leg comparisons preserve the lifts. On (1) their leg comparisons are the composition and naturality isomorphisms, so they preserve through the full tower. In terms of the certificate format of *Closure certificates with former applications*, §§1 and 5, take the two projections of $D(u,v)$ in a slice over a generic parameter, with arbitrary maps on both legs. Formula (1) displays the limit comparison needed for the recursive instance over the new pair parameter. The output of one hom step has the opposite variance, and the next step returns to the starting variance. This generalises the section case of §5. The off-base side test is needed when $P$ varies.

**Preservation from the whole action comparison.** Consider a map $T$ between two such outgoing commas over the same $B$ (pull the second one back first if necessary). Suppose its comparison with postcomposition is invertible over the whole object of pairs $(h,b)$, with the given square on the lift. For a fixed $h$ and varying $h'$ as above, let $D_{r'}$ denote the target fibre of the first comma over $r'$. Rewrite (1) as

$$
 \operatorname{Hom}_{D}(h,h')
 \simeq
 \big( B(r,r')\xrightarrow{\,b\mapsto b_!h\,}D_{r'}\big)
                    \downarrow h'.
 \tag{2}
$$

A vertical arrow $b_!h\to h'$ is exactly the side in $P$ and the filler of (1). The inverse pastes it after the canonical lift. This works in families by the identical square presentation. Under (2) the hom map of $T$ is induced by $T_{r'}$, the comparison $b_!Th\simeq T_{r'}(b_!h)$ and the identity at $Th'$. Indeed apply $T$ to that factorisation and use its given lift square. The equality of the resulting maps up to invertible cell uses naturality **over the whole parameter $b$**. Consequently the hom map is a map of comma diagrams of the preceding paragraph. This proves preservation in every higher hom, even between arrows whose own fillers need not be invertible. At level one it is immediate by the lift comparison and vertical equivalences. The proof is relative at the generic pair, and the first-leg version is dual.

Conversely, a preserving map takes the distinguished family of canonical lifts to a distinguished family. Apply (tr-lift) and (tr-cc) to compare it with the canonical family in the target. This gives an invertible comparison over all pairs. For a map fixing both endpoint projections the vertical comparison has identity sides, so its filler is exactly the action comparison, invertible as a family by the lax square test. For clarity, the canonical family here is the postcomposition square with constant off-base side and unit filler. Its mixed cells are distinguished by (1), since the off-base principal cell is degenerate and the filler is the corresponding unit comparison. This also identifies it with the (FIB-tr) lift by (tr-cc). These arguments use the distinguished-family clause of §9.2 throughout.

## 4. Descent over the presentation

Use two consequences of Chapter 9, §9.2. Work with preserving maps and their invertible comparisons.

1. Over $K^0$, such maps of cocartesian fibrations glue from maps over $L,R$ with an invertible comparison of transports over $H$. Indeed the pseudo leg identifies the component over $H$ with the restriction from $L$, and the lax leg gives the stated comparison. DESC₁ supplies the map, DESC-cc its preservation, and the higher rows the comparisons between maps. For cartesian fibrations use the reverse presentation, with $H\to R$ pseudo and $H\to L$ lax and reversed cocone cell. Eliminating the pseudo leg gives exactly the same cell $\lambda$ in $K^0$. Thus the same test for invertibility holds in either variance. If the two vertex maps are equivalences, conjugate the transport comparison by their inverses, glue, and lift the two cancellations. This tests a **preserving map** on $L,R$.
2. For fibrations already defined over $K$, a preserving map of their restrictions to $K^0$ extends essentially uniquely. For each attachment, restriction from $Q\otimes D^2_{\mathrm{inv}}$ to $Q\otimes D^2$ identifies the maps between two given marked diagrams with the preserving maps between their underlying diagrams. To see this, present both by the two parallel edges and the cell between them, with constant coefficient $Q$. In the marked presentation the transport comparison at the cell must be invertible. Both diagrams already satisfy this. Their map has the same components and edge comparisons, and its compatibility at the cell is already invertible by the preserving-map clause at the **unmarked** presentation. These are exactly the data at the marked presentation. The same reading applies to invertible comparisons between maps. This is the restriction argument of Lemma L, Step 4, with correction L3. DESC at the pseudo pushout now glues that map back, with preservation by DESC-cc. Repeat for the second attachment.

In particular a preserving map over $K$ invertible on $L,R$ is invertible. One can also check the extra vertex of each pushout directly by restricting it to either edge of the marked disk, an equivalence. We never use descent for arbitrary nonpreserving maps at a lax marking.

## 5. Full faithfulness with a varying source

We must invert the particular map

$$
 \Delta_\kappa:[I,K]\longrightarrow
           (K\times K)\times_{Z\times Z}[I,Z].
 \tag{3}
$$

Regard (3) over its **source** copy of $K$. It preserves cartesian lifts by the diagram calculation of §3, applied to the identity legs and to $\kappa$ on both legs. By §4 it suffices to restrict that source to $i_0$ and $i_1$. This uses the presentation of $K$ only. In particular it makes no detection assumption about $Z$.

Write $A=L$ or $R$, $i=i_j:A\to K$ and $z=z_j:A\to Z$. The restricted map, now viewed over the **target** $K$, is

$$
 d_A:E=(i\downarrow 1_K)\longrightarrow P=(z\downarrow\kappa).
$$

Both projections to $K$ are cocartesian, and $d_A$ preserves their lifts by §3. The source parameter runs over all of $A$. We construct a preserving inverse $\theta:P\to E$ by §4.

For $A=L$, the restrictions of $P$ to $L$ and $R$ are $[I,L]$ and $H$. Indeed the endpoints of $I$ are fully faithful by §1, hence so are their pullbacks $z_j$. On these pieces take

$$
 f\longmapsto i_0 f,\qquad u\longmapsto\lambda_u .
$$

The first map is induced by a map of comma diagrams. On the second piece $E$ restricts to $(i_0\downarrow i_1)$. The map into this comma has the whole action comparison $i_1 b\,\lambda_u\simeq\lambda_{bu}$ by the $Q_t$ attachment. Formula (2) gives preservation, including in the higher hom fibrations. Over $\lambda$ the transport of $P$ is $(f,u)\mapsto uf$ and that of $E$ postcomposes by $\lambda_u$. This is the comma lift description, or (tr-cc) applied to its canonical squares. The comparison needed for gluing is exactly

$$
                     \lambda_u\,i_0 f \simeq \lambda_{uf}
$$

over $Q_s$. This is the other attachment. For $A=R$, the pieces of $P$ are initial and $[I,R]$ by §1. Use the unique map and $g\mapsto i_1g$. The edge comparison has initial domain. In each case §4 gives $\theta$ on $K$.

**The two cancellations.** For $d_A\theta$ the vertex comparisons to the identity are those specifying $\kappa i_j\simeq z_j$ and $\kappa\lambda\simeq\mathrm{ev}$. They agree over the edge since $\kappa$ sends the $Q_s$ filler to the unit comparison of the canonical square defining composition in $Z$. This agreement is part of the evaluation cocone, also for families. Hence $d_A\theta\simeq 1_P$ by §4.

For the other composite it suffices to know that a preserving endomorphism $m$ of $E$ over $K$ fixing the identity section $j:A\to E$ up to equivalence over $K$ is equivalent to the identity. Here is a direct (FIB-tr) proof. Write $a:E\to A$, $k:E\to K$ for the projections and $\alpha:ia\Rightarrow k$ for the universal arrow. There is a distinguished family

$$
                            ja\Rightarrow 1_E
                      \quad\text{over }\alpha .
$$

It is the canonical postcomposition lift starting at the identity, followed by the unitor. Its off-base side is constant and the square has unit filler. Equivalently its defining square uses the minimum of the two interval coordinates for the prefix of $\alpha$. Apply $m$ and identify $mja\simeq ja$. Both the original family and this new one are distinguished lifts from the same start over $\alpha$. By (tr-lift) and (tr-cc) their targets are each equivalent over $K$ to the transport of $ja$, giving $m\simeq1_E$. This argument uses preservation of the **family** and requires no uniqueness theorem for unrestricted lax transformations. Apply it to $m=\theta d_A$, which fixes $j$ by the vertex formula for the piece $A$.

Thus each restriction of (3) is an equivalence of underlying objects. As a map over $A$ it is consequently an equivalence over $A$ too (transport its inverse along the cancellations). Cartesian descent in the source now proves (3) invertible. Denote this evidence by $e_1$.

## 6. Conclusion and scope

Use §1 with $q=\kappa$ to obtain $\widehat w,e_w$ and evidence $e_2$ for $e_w$ invertible. The final rule instance is

$$
          \operatorname{eqpt}(\kappa\,;\ e_1\,;\
                              w.(\widehat w,e_w,e_2)).
$$

The collage, comparison and $e_1$ precede the fresh variable. The comma calculations are separate uniform scheme arguments. No recursive call on (3), or open cyclic hypothesis for invertibility, occurs under this rule. The resulting inverse comes with invertible cancellation cells. No definitional reduction on objects is asserted.

For a target $Y\to I$, a map $K\to Y$ over $I$ consists, by its presentation, of maps on $L,R$ and a map $H\to H_Y$ over them whose two action comparisons are invertible. Indeed currying the crossing cell gives the latter map and the two pushouts impose the two marks. By §3 these are precisely the two preservation requirements. The colimit and marking universal properties include the invertible comparisons and their higher coherences. Composing with the inverse of $\kappa$ therefore implements (COLL), with restriction as its inverse. For lax cells use the same statement on $Z\otimes D^k\to Z\to I$ with prescribed boundary. The crossing object there must be computed for the whole cylinder.

As a check, over two terminal ends the action conditions reduce to the unit comparisons. The result gives $\Sigma H\simeq Z$, in particular for the walking arrow and the walking retraction as crossing objects. No bound on the dimensions of $Z$ entered. What remains separate is deriving (EQ-pt) itself from the older assumptions. The construction above supplies its premises for the collage, and gives no elimination of that rule.

**Verification level.** This is a paper argument using the schemes as stated. In particular §3 gives the recursive comma calculation at the level of those schemes. I have not encoded a raw cyclic certificate for it or type-checked this derivation. The certificate format used here is the one referenced by Chapter 9, §9.2, “Evidence”. The proof uses the variable-source version in §3, so a checker test of only the point-source comma would cover less.

## Sources at the version used

- *Closure certificates with former applications*, §§1 and 5, on generic bases and named limit comparisons
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/former-certificates.md>
- *Independent check of the partial r6 answer*, §1, addendum on the alternating variance and Lemma C
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/reviews/cores-r6-partial-answer-check-2026-12-22.md>
- *Can (EQ-pt) be derived?*, §§0–1, on the separate redundancy question
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/eq-pt-derivability.md>
- Chapter 3, §§3.3, 3.7 and 3.9, on (EQ-pt), complete evidence and schemes
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/spec/03-invertibility-markings.md>
- Chapter 6, §6.8, on FULL
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/spec/06-limits-representables.md>
- Chapter 9, §9.2, on both variances of DESC, (FIB-tr) and (tr-cc)
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/spec/09-ordinary-math.md>
- *Kernel soundness*, §50, on the choice of rules in $K_A$
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/kernel-soundness.md>
- *Objects over an arrow, and equivalences tested at points*, §§1, 3–4, for the presentation and original proof
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/collage-rule.md>
- *Check of the collage rule*, §1, on the distinction between vertex and family tests
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/reviews/collage-rule-check-2026-12-22.md>
- *Truncation of initial models, derived*, §5.2, for the interval calculation
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/truncation-of-initial-models.md>
- *Outgoing lax commas with a variable source*, §§1–2, for the relative hom and radial calculations
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/conjectures/answered/invertibility-cores-exactness-r6-revised-outgoing-2026-12-22.md>
- *DJ and cocartesian fibrations over L*, §§15.2–15.3, for Lemma L and L3
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/dj-over-l.md>
- *Do groupoid-parametrised globes detect equivalences?*, “The language” and “A sufficient form”, for the earlier question
  <https://github.com/AHartNtkn/CaTTExp/blob/a2f867a42918868c0bd6b9684ab585a7a7139637/notes/conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md>
