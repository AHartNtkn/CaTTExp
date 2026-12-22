# What the decorated examples decide

This note and *Descent with marks in every positive dimension* address the second-round question on invertibility cores. I use the recursive pseudo comma test and classifier-valued descent as specified in that note. **Partial resolution.** Question 2 has a negative answer for both families. Question 3 has a positive answer with all degrees present and a counterexample to the single-degree strengthening. The note *Recovering marked intervals from pseudo factorisations* supplies the high-core counterpart to §2 below. Its §4 gives a common term scheme for both families across all the proposed models.

Question 1 for arbitrary interpretations remains open. The missing step is to derive detection for the new monos without referring to the form of the extra structure on cells, or to separate every term in another model. Sections 3–4 give sufficient principles for Question 4. In particular, §4 gives a common detection rule that holds even where both ordinary and suspended evaluation fail to be dense. It does not establish an absolute weakest addition.

## 1. The suspension-hom test fails even with descent

In $M$ of the descent note, take the tensor with at-least-one-factor marking and use $I$ with its least marking. Put
$$
 H(A)=\{(s,t)\}\times_{\Sigma A\times\Sigma A}[I,\Sigma A].
$$
In the ambient, the crossing hom of the suspension is $|A|$ (Loubaton, arXiv:2406.05425, Proposition 2.3.3.6, in the interval-last convention). To see exactly which cells are marked, put on the ambient suspension the original marks shifted up one on the crossing hom, only equivalences elsewhere, and only equivalences in dimension one. This is closed. At cut zero a nontrivial crossing can only be composed with endomorphisms at the poles, which are trivial. Higher cuts are cuts of the hom. The cylinder quotient preserves these marks, since its pure positive cells at the ends collapse and its mixed marked generators are suspended marks. Conversely each suspended mark is the image of that generator. This proves equality with the generated marking. The fixed-endpoint residual shifts it back. Hence the actual unit $A\to H(A)$ is an equivalence, naturally and also over the discrete dimension index.

Let $C\subset |Y|$ denote the ambient profile core. The groupoidal index and ordinary globes of the evaluation have least marks. Here groupoidal objects in $M$ are precisely the ordinary spaces with their unique marking. Indeed the underlying residual by the least interval is the ordinary residual, and all marks on a space are forced. Every tensor, product and discrete-index sum used for the evaluation domain therefore has least marks. It follows that
$$
 P_S(Y)\simeq C^\flat\quad\text{over }Y.
$$
In detail, evaluation factors through this mono, giving a map from the image by initiality. The underlying mono of the image contains all the globes of $C$, so it is an equivalence onto $C$ by **ambient** globe detection. Forgetting detects the underlying monomorphism by the diagonal pullback. The inverse from $C^\flat$ automatically preserves marks. The natural unit calculation identifies $Q_S$ and any finite iteration of the same replacement and pullback with $P_S$.

Choose $r=1$ for any $k$-core, and $r=p$ for the $p$-low core. Take $Y=W=B^r\mathbb N$ with all marks and $h=1$. This strict example has only identities outside degree $r$ and has no nonidentity equivalences. It is complete, since the only possible invertible elements under addition are zero and higher comparisons are identities. The test passes even with groupoidal parameters. A factorisation through the displayed mono would mark $1$ in the least marking, which is impossible. This answers Question 2 negatively. It uses no claim about the higher cells of a free globular quotient.

## 2. Low cores do have a different term throughout $M$

Write $d=p-1$, $U=D^d$, $V=\partial D^d$. Take
$$
 A=[U,Y]\times_{[V,Y]}\operatorname{Core}([V,Y]),\qquad
 L=\operatorname{Full}(A\,;\ \text{principal }d\text{-cell and all positive faces invertible}).
$$
Here $\operatorname{Core}$ is the all-level groupoid term. There are finitely many point tests, using the iterated fixed hom for the top cell if necessary. Equivalently test the globe for equivalence to the constant at its initial vertex by successive collapse. Set
$$
 T_p(Y)=\operatorname{Im}_Y(L\otimes U\xrightarrow{\rm ev}Y).
$$
The boundary restriction to the groupoid is important. Without it the parameter could contribute unwanted low cells on proper faces.

**Why it works in this model.** In the underlying category evaluation lands in the low core. On a parameter globe times a proper face it factors through the evaluation of a space of admissible boundaries. All positive cells of those boundaries go to invertibles, and positive mixed cells with a space factor collapse. On a parameter vertex times the top globe use the point test. The remaining mixed generators have dimension $>d$. The paste and generation checks of the descent note finish the assertion. Equip the ambient low core with the marks restricted from $Y$.

For surjectivity including marks, let $b$ be an admissible $n$-cell, $n>d$. Put $m=n-d$. A map $D^n\to |Y|$ is equivalently a map
$$
 D^m\otimes D^d\longrightarrow |Y|
$$
constant in the first variable over the boundary of the second, with the boundary values part of the data. This is the iterated suspension pushout. For the induction write the last globe as a suspension, collapse the two ends first and then impose the preceding boundary condition in the crossing hom. Equivalently curry $d$ times in fixed-endpoint lax homs. The top tensor generator goes to $b$. Each parameter vertex gives a $d$-face and the boundary diagram is constant in the parameter, so the curried globe lies in $L$. If $b$ is marked then this $m$-cell is marked in $L$. Its evaluations on proper faces are degenerate, and its top evaluation is $b$. The core factor has only identities on this globe. Thus $b$ is hit by a marked generator of the domain. At $n=d$ take a point of $L$, and at $n<d$ pad by identities and restrict to a face. In both cases the positive cells in question are already invertible.

Image recursion into the restricted core, underlying globe detection and these marked preimages now identify the mono with that restricted core. For any map into $Y$ with admissible cells the ambient lift automatically respects the restricted marks. Its space of lifts is unchanged. This proves the full lifting rule in $M$.

In particular, **even for the entire low family**, $(R_S)$ need not hold in a structure in which a single term scheme works. The examples of §1 violate it, since localisation of the identity-test example is an equivalence. For the high family the degree-one model already separates the two properties. There the same suspension hom makes every arrow marked by the vertex test, so $Q_S$ gives the restricted core by evaluation of the sharpened globes, whereas $P_S$ fails on the marked interval. Degree-one descent follows by the fibre-part argument of the descent note with just degree one. These are semantic separations from necessity of the particular image criterion.

The proof for $T_p$ uses both generation of cells of a tensor and detection of a mono **with restricted marks** by underlying globes plus marked preimages. The seven items do not state the latter detection property. For instance in the single-degree convention with only degree $p$ marked, the $m=1$ parameter cell cannot carry a degree-one mark, and its mixed product with the top of $U$ is not marked by the pure tensor rule. On the example in §1 the marked $p$-cells contributed by the parameter at vertices evaluate to identities up to equivalence by the boundary restriction. Thus this particular repair also fails as a universal formula.

## 3. A sufficient additional detection rule

There is an alternative to requiring full image density. It is useful to separate the two directions of lifting. Suppose a natural mono $i_Y:D(Y)\to Y$ has the globe-level property (including all faces) and receives evaluation of all admissible globes, with parameters. Assume the following restricted test for this chosen scheme.

> For every $h:W\to Y$, if the pullback of $i_Y$ along $h$ admits the internal evaluation of $W$, it is an equivalence.

Then $i$ has the required lifting rule. Postcompose evaluation by a passing $h$ and use the parameterised admissibility map. The test gives a section, unique as the pullback is monic. Conversely, apply the globe-level property. In the other direction, if $i$ has the lifting rule, every pullback in the test satisfies it. Indeed the lifted evaluation and globe-level property show that $h$ passes, and its lift splits the pullback. Thus this is exact among detection rules for pullbacks of a **specified** scheme. For $P_S$ it has the strength of $(R_S)$ given the stated globe facts. For $T_p$ it holds throughout $M$ where $(R_S)$ fails. This distinction prevents inferring that every term must validate the test for $P_S$.

A second sufficient principle uses the suspension hom on all globes. More precisely require
$$
 W\times_{H(W)}\operatorname{Im}_{H(W)}
 \big(G_{\rm all\ globes}(W)\times_N H_N(U_{\bullet})\to H(W)\big)
 \simeq W
$$
by its projection. Here the index takes **all** globes with no profile test. Require also the globe-level soundness of $Q_S$. Naturality of the suspended evaluation and image recursion give a map from this displayed object to $Q_S(Y)$ over any passing $h$. Soundness gives the converse. This suffices for both families and is strictly less demanding than ordinary density in the presence of the two soundness assumptions, as witnessed by the degree-one model. Indeed ordinary density implies the displayed projection is an equivalence since the unit from each ordinary globe lifts evaluation to the displayed pullback.

This does not give a least principle across arbitrary term schemes. The scheme-specific equivalence is only a minimality statement in the indicated class.

## 4. A common sufficient rule that survives both counterexamples

One can instead test a fixed list of maps into an arbitrary $W$. Neither the premise of that rule nor those maps mention a profile, a passing map, or a proposed core. Unlike ordinary density and the suspended version of §3, the rule works in **both** kinds of decorated models.

Fix $d\ge1$. Write $E_j(W)$ for the domain $J_j\otimes D^{j-1}$ of the endpoint evaluation of *Recovering marked intervals from pseudo factorisations*, §3. Write $A_d(W)$ for the pullback $A$ of §2 above **before** the full restriction. Write $Q_*(W)$ for §3's suspended image pullback using every globe. Use the four maps into $W$
$$
 \operatorname{dom}(\mathrm{ev}_W),\qquad
 Q_*(W),\qquad
 \coprod_{j=1}^{d} E_j(W),\qquad
 A_d(W)\otimes D^d .
$$
The first, third and fourth maps are evaluations. The second is projection. All coproducts here are finite. The first map is the ordinary internal evaluation in the question.

**Detection at a cut.** A mono into $W$ admitting these four maps is an equivalence.

For precision, use the following local compatibility and soundness assumptions alongside detection. Stating them explicitly avoids claiming any recognition theorem for arbitrary abstract interpretations of the formers.

1. Endpoint evaluation is natural for postcomposition, and for a family of invertible arrows the full subobject of the two endpoint factorisations projects equivalently to the indexing space. The construction may use any space of indices mapping to the universal one.
2. An $m$-cell of $A_d(Y)$, $m>0$, with invertible top mixed evaluation in degree $m+d$ is invertible. For this assertion the boundary already lies in the groupoid of boundary diagrams.
3. The two resulting image monos below send all globes to admissible globes. The first uses $S=[d+1,\infty)$ and the second $S=[1,d]$. As for $P_S$ in the question, ordinary admissible evaluation postcomposes on a passing map and suspended evaluation does likewise using the same indices.

Use the monos obtained by taking the image in $Y$ of the coproduct of the following summands, with their evident maps to $Y$.

| Summand | High cut | Low cut |
|---|---|---|
| Ordinary admissible evaluation | $\operatorname{dom}(e^S_Y)$ | $\operatorname{dom}(e^S_Y)$ |
| Suspended image | $Q_S(Y)$ | $Q_S(Y)$ |
| Endpoint evaluations | $\coprod_{j=1}^{d}E_j(Y)$ | $\operatorname{Core}(Y)$ |
| Boundary-restricted evaluation | $\operatorname{Core}(A_d(Y))\otimes D^d$ | $L\otimes D^d$ of §2 |

**Proof of sufficiency.** Pull the appropriate mono back along a passing $h:W\to Y$. The first two maps in the detection test lift by postcomposition and image recursion. At the high cut all endpoint maps lift by naturality. The map $A_d(W)\to A_d(Y)$ takes every positive cell to an invertible cell by assumption 2, since its top mixed evaluation has degree at least $d+1$. Apply the known groupoid lifting rule and tensor the lift with $D^d$. This gives the last map.

At the low cut $A_d(W)\to A_d(Y)$ lands in $L$ by its point tests. For each $j\le d$ postcompose the endpoint factorisations into the family for the image $j$-cells, keeping the original indexing space. They are invertible arrows in the fixed hom by collapse of the principal cell. By assumption 1 the new endpoint object is equivalent over the index to the index itself, with inverse the left degeneracy. Thus the composite evaluation is equivalent to evaluation of the source $(j-1)$-face with a space of parameters. This lands in $\operatorname{Core}(Y)$ since those faces and all their positive faces pass. More explicitly it is the evaluation of a family of globes with all positive cells invertible, so use postcomposition into the all-level admissible index and the groupoid rule for that evaluation. Here one needs the elementary globe fact that a family of entirely invertible globes with space index evaluates through the groupoid core. It follows also by successive collapse to a family of points. This accounts for the third map. Detection now splits the pullback in either case. Soundness gives the reverse implication.

**Checks and strength.** In the ambient and the proposed marked models, assumption 1 follows from the calculation of the endpoint homs and functoriality of the two degeneracies. For assumption 2 transport the boundary along its equivalence to work in the fixed fibre. More explicitly the family of fixed homs over the space of boundaries has transport by conjugation with boundary equivalences, using the iterated hom description. An invertible boundary comparison can be removed by composing with this transport equivalence. On a globe the change is by equivalence of diagrams, so preserves invertibility of the top evaluation. In the fixed fibre the assertion is ordinary invertibility in the iterated hom. The boundary space and the residual by ordinary globes have the same underlying objects in all the examples, so the same test applies. For soundness of the only new high summand, the first factor is a space and the second a $d$-globe. All other summands land in the appropriate ambient restricted core by the earlier evaluations, hence so do the images.

For detection, the first map gives the underlying equivalence by ambient globe detection. In a single-degree model the second map is already an equivalence. In $M$ every marked cell of degree at most $d$ is hit by the third map, and every marked cell of degree greater than $d$ is hit by the fourth by the suspension argument of §2, now with no restrictions on the bottom faces. Thus the underlying inverse preserves marks. In particular the rule holds throughout $M$ even though ordinary density, suspended density and $(R_S)$ all fail there. Each of the first two density principles implies detection immediately. This comparison of strengths holds with the same compatibility and soundness hypotheses on both sides. The rule gives a sufficient addition without requiring $(R_S)$ for **either** cut. There is no proof here that detection at a cut follows from the seven items or is necessary for an arbitrary solution.


## Scope of verification

The arguments are mathematical proofs at the level of the stated ambient results. The accompanying Python check enumerates 1,678 factorisations in a skeleton of finite sets of size at most three, including tests of 11 split non-isomorphisms. It also checks the additive marking example with coordinates capped at five. It finds 91 total marks and 36 generated marks. These tests address the elementary calculations only. The higher categorical arguments have not been formalised or independently reviewed.
