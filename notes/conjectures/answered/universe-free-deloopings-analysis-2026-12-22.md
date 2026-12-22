# Finite deloopings by taking frames

**Yes to Questions 1 and 2.** For every external integer $n\ge -1$ and every $n$-type $F$, the proposed $B=\|A_{n+2}\|_{n+1}$ and descended family work. The construction is one rule schema. The join estimate of Question 3 follows along the way.

The key is to compute the **total space of frames**. Write $G=(F\simeq F)$ and $T_k=\sum_{a:A_k}(E_k(a)\simeq F)$. Then

$$
 T_0\simeq G,\qquad T_{k+1}\simeq T_k*G,\qquad
 \operatorname{fib}_{\kappa_k(x,y)}(d)
 \simeq \big((x,q\circ d)=_{T_k}(y,q)\big)
$$

where $\kappa_k$ is transport, $d:E_k(x)\simeq E_k(y)$ and $q:E_k(y)\simeq F$. A frame $q$ exists merely, which suffices for a connectivity claim. Thus each pushout adds one to the connectivity bound for the frames, and passing to paths costs one. We never need a presentation of the paths of an arbitrary pushout.

## 1. Rules and conventions

All statements with a type or family parameter are schemas in the ambient context. For instance, “for each $r$-type $Z$” below means we carry out a derivation with such a $Z$ given. There is no internal quantifier over types. Write $\eta_r$ for truncation, $\operatorname{fib}_f(y)=\sum_x(fx=y)$, and $\operatorname{isEquiv}(f)=\prod_y\operatorname{isContr}(\operatorname{fib}_f(y))$. An $r$-connected type has contractible $r$-truncation. An $r$-connected map has $r$-connected fibres. For indexing, every type is $(-2)$-connected and a $(-2)$-type means a contractible type. No $(-2)$-truncation former is required.

We use ordinary HoTT dependent products. To make the extensionality input explicit, with the usual $\Pi$-η and pushout point computation rules one can derive it here. Form $I=1\sqcup_1 1$ and use its two points and glue path. Given $h:\prod_a(fa=ga)$ for dependent functions, recurse on $I$ in context $a$ with endpoints $fa,ga$ and path $ha$. Abstract in $a$ to get a map from $I$ into the dependent product. Its action on glue gives $f=g$. In particular products of contractible types are contractible. For full function extensionality, fix $f$. The type

$$
 \sum_g\prod_a(fa=ga)
$$

is a retract of $\prod_a\sum_b(fa=b)$ by pairing and projecting pointwise, hence contractible. The total map from $\sum_g(f=g)$ induced by pointwise evaluation of paths is therefore an equivalence. Its maps on fibres over $g$ are equivalences too. Indeed, the fibre of a total map $(g,u)\mapsto(g,h_g(u))$ at $(g,v)$ reduces by the pair path rule and $J$ on the first component to the fibre of $h_g$ at $v$. This proves the required path rule for products. Compare the interval argument in the [HoTT Book, Lemma 6.3.2](https://arxiv.org/pdf/1308.0729#page=192).

We use the following elementary consequences. Products preserve truncation levels by induction using the product path rule. Sums with base and fibres of the same level preserve that level by the dependent pair path rule, with the contractible case given by taking centres. Contractibility is a proposition since, given a contraction, all path spaces are contractible by $J$ and contraction, so any two choices of centre and contraction agree. Thus being an equivalence, being truncated and being connected are propositions by products and recursion on the level. In particular $U\simeq V$ is an $n$-type for $n\ge-1$ if $V$ is one, as a subtype of $U\to V$.

## 2. Two calculations with pushouts

### Taking the total space

Let $P=L\sqcup_C R$ have legs $f,g$ out of $C$, inclusions $i,j$ and glue $s_c:i(fc)=j(gc)$. For any family $D$ on $P$, its total space is the pushout of

$$
 \sum_l D(il)
 \ \longleftarrow\ \sum_c D(i(fc))
 \ \longrightarrow\ \sum_r D(jr)
$$

with legs $(c,u)\mapsto(fc,u)$ and $(c,u)\mapsto(gc,(s_c)_*u)$. Indeed a map out of the total space into $Z$ curries to a section of $p\mapsto(D(p)\to Z)$. Pushout elimination gives the two maps on the ends and the equations

$$
 h_L(fc,u)=h_R(gc,(s_c)_*u).
$$

This is an equivalence of mapping types. The inverse is elimination, its restriction computes the data by the point and glue rules and function extensionality, and the other composite agrees with the original section by pushout induction. In that induction the point comparisons are reflexivity and the glue square is the glue computation for the recursor applied to the section's own dependent action. Equivalently use the matching rule for maps into the constant family $Z$. The comparison from the displayed pushout into the total space thus induces equivalences by precomposition. Taking $Z$ successively to be its domain and codomain gives an inverse and both inverse laws. This argument also justifies reindexing a span by equivalences commuting with its legs up to homotopy, since it preserves the type of cocones.

### Connectivity of an ordinary join

For an $r$-connected $X$ and an $r$-type $Z$ the constant map
$c_X:Z\to(X\to Z)$ is an equivalence. For $r\ge-1$ factor through maps out of $\|X\|_r$, using contraction and truncation elimination with uniqueness by induction. For $r=-2$ both sides are contractible. Conversely, to prove $r$-connectivity for $r\ge-1$ it suffices to have this equivalence at $Z=\|X\|_r$. Obtain a constant value for $\eta_r$ and extend its pointwise comparison to a contraction by truncation induction.

Suppose $X$ is $m$-connected and $Y$ is $m'$-connected. Put $t=m+m'+2$. For a $t$-type $Z$ the map

$$
 c_Y:Z\longrightarrow(Y\to Z)
$$

has $m$-truncated fibres. Induct on $m$ starting at $-2$, where $t=m'$ and this is the previous equivalence. For the successor step, a map has $m$-truncated fibres iff each of its path maps has $(m-1)$-truncated fibres. Indeed the paths between $(u,p)$ and $(v,q)$ in a fibre are the fibre of the path map at $p\cdot q^{-1}$, writing paths in traversal order. Every target path occurs by taking $q$ reflexivity. By function extensionality and $J$, the path map of $c_Y$ at $z,z'$ is $c_Y$ for $z=z'$, a $(t-1)$-type. This gives the induction step.

Now $X*Y$ is the pushout of the projections from $X\times Y$. Currying its cocones gives

$$
 (X*Y\to Z)
 \simeq \sum_{b:Y\to Z}\left(X\to\operatorname{fib}_{c_Y}(b)\right)
 \simeq \sum_{b:Y\to Z}\operatorname{fib}_{c_Y}(b)
 \simeq Z.
$$

For the middle equivalence use $m$-connectivity of $X$ on the fibres just computed. Read backwards, a $z$ gives $b=c_Y(z)$ and the constant function at $(z,\mathrm{refl})$, exactly the constant cocone. Thus $X*Y$ is $t$-connected.

**Fibrewise version (Question 3).** Let $h:A\sqcup_{A\times_X B} B\to X$ be induced by $f,g$ with glue action $p:fa=gb$. Apply the total space calculation to $D(w)=(h(w)=x)$. The middle object has points $(a,b,p,u:fa=x)$ and the two projections give $(a,u)$ and $(b,p^{-1}\cdot u)$. This identifies it over both ends with $\operatorname{fib}_f(x)\times\operatorname{fib}_g(x)$, since from $u,v$ one recovers $p=u\cdot v^{-1}$ with inverse laws by $J$. Thus the fibre is the ordinary join of the fibres and the estimate follows. Compare [Rijke, *The join construction*, Theorems 2.2 and 6.9](https://arxiv.org/pdf/1701.07538). The proof here uses only individual test types and works without a type of all truncated types.

## 3. The finite stages

Start with $A_0=1$, $E_0(*)=F$. Given $A_k,E_k$, write $E=E_k$ and form

$$
 A_{k+1}=A_k\sqcup_{T_k}1,\qquad
 T_k=\sum_{a:A_k}(E(a)\simeq F).
$$

Use pushout descent for $E_{k+1}$ with pieces $E,F$ and clutching equivalence $e$ at $(a,e):T_k$. Each stage is merely $F$ fibrewise by pushout induction into the proposition $\|E_{k+1}(z)\simeq F\|_{-1}$, using the previous result on the left and the given comparison on the right. The glue condition holds by propositionality. Hence every fibre is an $n$-type by propositional elimination. There is a specified point with a specified frame at every stage, using the right point at each successor.

At every successor stage we have $\prod_z\|j(*)=z\|_{-1}$. Use pushout induction into this proposition. At $i(a)$ eliminate the mere frame into the proposition, using the inverse glue from the right point for each actual frame. At the right use reflexivity. This gives a contraction of $\|A_{k+1}\|_0$ by applying $\eta_0$ to these paths inside propositional elimination and then using set truncation induction.

Apply §2 to $D(z)=(E_{k+1}(z)\simeq F)$. Under the descent comparisons, the span computing $T_{k+1}$ is

$$
 T_k\ \xleftarrow{\ (a,e,u)\mapsto(a,u)\ } \sum_{a:A_k}\sum_{e:E(a)\simeq F}(E(a)\simeq F)
 \ \xrightarrow{\ (a,e,u)\mapsto u\circ e^{-1}\ } G.
$$

In fact transport of a map **out of** a moving fibre precomposes with inverse transport, by $J$. The descent computation identifies that transport with $e$. This is the entire twist. The map to the product of the ends is an equivalence with inverse

$$
 ((a,u),g)\longmapsto (a,g^{-1}\circ u,u).
$$

Both composites reduce by the inverse and unit laws for equivalences. In particular this is an equivalence of spans, including the projections. We get $T_{k+1}\simeq T_k*G$. Since $T_0\simeq G$ and $G$ contains the identity, §2 gives

$$
 \boxed{T_k\text{ is }(k-1)\text{-connected}.}
$$

This estimate uses no truncation bound on $F$.

## 4. Paths and transport fibres

**Paths of a truncation.** For $r\ge-1$, $a,b:X$, and $\eta:X\to W=\|X\|_{r+1}$, the canonical map

$$
 \delta_b:\|a=b\|_r\longrightarrow(\eta a=\eta b),
 \qquad |p|_r\longmapsto\operatorname{ap}_\eta(p)
$$

is an equivalence. Here is the precise use of truncation descent in the encode–decode argument of the [HoTT Book, Theorem 7.3.12](https://arxiv.org/pdf/1308.0729#page=237).

Fix $a$. Descend the family $b\mapsto\|a=b\|_r$ to a family $C$ of $r$-types on $W$ with comparisons $s_b:\|a=b\|_r\simeq C(\eta b)$. Put $c=s_a(|\mathrm{refl}|_r)$. Encode $p:\eta a=w$ by $p_*c:C(w)$. Define

$$
 d_w:C(w)\to(\eta a=w)
$$

by dependent truncation elimination on $w$, giving $\delta_b\circ s_b^{-1}$ at $\eta b$. The motive is $r$-truncated, hence admissible. Then $d_w(p_*c)=p$ by $J$, with the reflexivity case given by the computation of $d$ and the inverse law for $s_a$. For the other composite the motive $\prod_{u:C(w)}((d_w(u))_*c=u)$ is also at most $r$-truncated. Reduce to $w=\eta b$, then to $u=s_b(|q|_r)$ by equivalence and truncation induction. The goal becomes

$$
 (\operatorname{ap}_\eta(q))_*c=s_b(|q|_r),
$$

which follows by $J$ on $q:a=b$. Thus $d_{\eta b}$ is an equivalence and $d_{\eta b}\circ s_b\sim\delta_b$, proving the claim. In particular the paths in an $(r+1)$-connected type are $r$-connected. No computation of a descended family as a judgmental equality was used.

**Fibres of transport.** Fix $x,y:A_k$ and $d:E_k(x)\simeq E_k(y)$. To prove connectivity of the fibre we can eliminate $\|E_k(y)\simeq F\|_{-1}$ into this proposition. Given the resulting $q:E_k(y)\simeq F$, the dependent pair path rule gives

$$
 \begin{aligned}
 ((x,q\circ d)=_{T_k}(y,q))
 &\simeq \sum_{p:x=y}
       ((q\circ d)\circ\kappa_k(p)^{-1}=q)\\
 &\simeq \sum_{p:x=y}(\kappa_k(p)=d)
 =\operatorname{fib}_{\kappa_k}(d).
 \end{aligned}
$$

The second equivalence composes both sides on the right by $\kappa_k(p)$, cancels $q$ on the left and reverses the path. These are equivalences on path spaces since composition with an equivalence has an inverse up to homotopy. For $k\ge1$ apply the path calculation at $r=k-2$ to $T_k$ and use §3. For $k=0$ the assertion is automatic. Hence for all $x,y$

$$
 \boxed{\kappa_k(x,y):(x=y)\longrightarrow(E_k(x)\simeq E_k(y))
       \text{ is }(k-2)\text{-connected}.}
$$

## 5. The descended family is univalent

Take $k=n+2$, write $A=A_k$, $E=E_k$ and $\eta:A\to B=\|A\|_{n+1}$. Truncation descent gives a family $\mathrm{El}$ of $n$-types and comparisons $\alpha_a:\mathrm{El}(\eta a)\simeq E(a)$. Take $b_0=\eta a_0$ at the specified framed point of §3. This gives $\mathrm{El}(b_0)\simeq F$. The mere paths from $a_0$ constructed in §3 give mere paths from $b_0$ to each $\eta a$, then to every $b:B$ by truncation induction into a proposition. As in §3, $\|B\|_0$ is contractible.

We use a small fact about the **canonical** extension. If $h:U\to V$ is $n$-connected with $V$ an $n$-type, its extension $\bar h:\|U\|_n\to V$ is an equivalence. Send $v$ to the image of the centre of $\|\operatorname{fib}_h(v)\|_n$ under the map to $\|U\|_n$ induced by first projection. This is a right inverse since at each truncated witness the image maps to $v$, by truncation induction using the witness's second component. It is a left inverse on $|u|_n$ by comparing the centre at $hu$ to $|(u,\mathrm{refl})|_n$, and everywhere by truncation induction.

At $x,y:A$ consider the composite

$$
 \|x=y\|_n
 \xrightarrow{\delta_y}(\eta x=\eta y)
 \xrightarrow{\kappa_{\mathrm{El}}}
 (\mathrm{El}(\eta x)\simeq\mathrm{El}(\eta y))
 \xrightarrow{\alpha_y\circ(-)\circ\alpha_x^{-1}}
 (E(x)\simeq E(y)).
$$

It sends $|p|_n$ to $\kappa_k(p)$ by $J$ on $p$, using $\alpha_x\circ\alpha_x^{-1}\sim\mathrm{id}$ at reflexivity. Hence it agrees by induction with the canonical extension of $\kappa_k$. The target is an $n$-type and §4 gives $n$-connectivity, so this composite is an equivalence. The outside arrows are equivalences by §4 and conjugation. Thus the middle arrow is an equivalence. Two truncation inductions into the proposition that transport is an equivalence give univalence at every pair in $B$.

**Independent check via the final frame space.** Write $D(b)=(\mathrm{El}(b)\simeq F)$ and $S=\sum_b D(b)$. This is an $(n+1)$-type. The map $T_k\to S$ given by $(a,u)\mapsto(\eta a,u\circ\alpha_a)$ is homotopic to a constant at some $s:S$ by $(n+1)$-connectivity of $T_k$. That homotopy gives $\prod_{v:D(\eta a)}(s=(\eta a,v))$ for each $a$, since precomposition by $\alpha_a$ is an equivalence. The motive $\prod_{v:D(b)}(s=(b,v))$ is an $n$-type, so truncation induction contracts $S$. Now §4 identifies each transport fibre, given a frame at the target, with a path space of $S$. This gives univalence again by mere existence of the frame. In particular this route requires no general assertion that truncation commutes with pullbacks.

## 6. Uniformity and classification

Given $n$, generate the context with $F$ and its $n$-truncation-level proof. Start with the unit stage. Repeat §3 exactly $n+2$ times, substituting the last context into the same pushout and family descent rules. Carry the proofs of mere framing and frame connectivity along with the stage. For the step from $k$ to $k+1$ instantiate §2 with $(m,m')=(k-1,-1)$. Generate its path-map induction by decrementing $m$ down to $-2$. Apply §4 at $r=n$ and §5. All level predicates expand by finite recursion on the external index. The construction uses no internal natural numbers, sequence of types or coherence data chosen from the structure of $F$.

| $n$ | Pushouts for the stages | Connectivity of $T_{n+2}$ | Connectivity of transport before truncation | Base |
|---|---:|---:|---:|---|
| $-1$ | 1 | 0 | $-1$ | $\Vert A_1\Vert_0$ |
| 0 | 2 | 1 | 0 | $\Vert A_2\Vert_1$ |
| 1 | 3 | 2 | 1 | $\Vert A_3\Vert_2$ |

At $n=-1$ the identity of $F$ still supplies the needed element of $G$, even without an element of $F$. At the base point, transport identifies loops with $G$ after conjugating by the chosen frame. Its composition law follows by $J$.

For a given family $H$ over $I$ merely $F$ fibrewise, the precise classification statement is

$$
 \operatorname{isContr}\left(
   \sum_{f:I\to B}\prod_{i:I}(H(i)\simeq\mathrm{El}(f i))
 \right).
$$

Indeed for fixed $i$ the type $\sum_b(H(i)\simeq\mathrm{El}(b))$ is a proposition. Paths from $(b,u)$ to $(b',u')$ are equivalent to the fibre of transport at $u'\circ u^{-1}$ by the pair path rule and cancellation, hence contractible. The type is merely inhabited using $b_0$ and the mere frame of $H(i)$, so it is contractible. Take products and pair pointwise to obtain the display. Conversely every pullback is merely $F$ by the mere paths from $b_0$. This formulation works with each $H$ separately.

The result is internal to the theory in the question. In particular forming $E(a)\simeq F$ uses dependent products in the current context. Transferring it to a different calculus would require those products or a derivation of the corresponding fibrewise equivalence objects there.

## 7. Finite check of the composition order

The accompanying Python script `universe-free-deloopings-check-2026-12-22.py` checks the set case for cardinalities 0 through 4. In $A_1$ an edge $e:0\to1$ lifts from $u$ to $v=u\circ e^{-1}$. Coning off the lifted edge in $A_2$ gives a triangle with sides $e,v,u$ on $01,12,02$. Contract the tree consisting of the identity-labelled $01$ and $12$ edges. The triangles with an identity side identify all three copies of each label and make the identity label trivial. The script verifies that the resulting relations are exactly $[e]\cdot[v]=[v\circ e]$. Every word therefore reduces to a single label, and transport distinguishes the labels.

The script also checks that lifting those triangles gives each triple of frames exactly once and tests the fibre calculation of §4 for every permutation triple. For $|F|=4$ there are 576 base triangles and 13,824 lifted triangles. These checks exercise the noncommutative order of composition. The proof for arbitrary $n$ is in §§1–6.
