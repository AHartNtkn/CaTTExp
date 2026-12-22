# Truncation and automorphisms invisible on globes

**Partial answer.** There is a finite test involving a single involution. The point hypothesis makes that involution trivial on each fixed-pole fibre, and even coherently trivial on all globes at once. The conclusion is equivalent to its being homotopic to the identity as an ordinary map in the model. This gives an exact additional principle and a sufficient condition on the model involving only automorphism groups. I have not derived the detection step from 1–6 or constructed a countermodel.

The reduction in §§1–3 uses item 1. In particular it needs neither generation in the model nor a comparison theorem for the images of cotensors. It applies to the whole object of parallel pairs, including nonconstant source and target.

## 1. One split map tests both parts of truncation

Use the notation of the question. Write $[A,C]$ for the lax cotensor, with the convention
$$
  \operatorname{Map}(W,[A,C])
    \simeq \operatorname{Map}(W\otimes\iota A,C).
$$
For $n\geq 0$ put
$$
  B=[D^n,C],\qquad E=[\partial D^{n+2},C].
$$
Choose one of the two $n$-faces $j:D^n\to\partial D^{n+2}$. The fold $b:\partial D^{n+2}\to D^n$ collapses each of the two $(n+1)$-globes by the same globe collapse. Thus $bj=1$. Set
$$
  r=j^*:E\to B,\qquad d=b^*:B\to E,\qquad rd=1.
$$

**Lemma.** The following are equivalent.

1. $C$ is $n$-truncated.
2. $d$ is an equivalence.
3. $dr$ is homotopic to $1_E$.

Here and below a homotopy is a path in the mapping space. In particular it need not be specified over $B$.

**Proof.** For the forward direction, apply the universal filler and collapse that filler, which is invertible by the groupoid condition. This factors $1_E$ through the doubling map $[D^{n+1},C]\to E$. The resulting universal $(n+1)$-cell is again invertible. Its collapse gives a right inverse of $d$, which already has left inverse $r$.

Conversely, the degeneracy
$$
  a:[D^n,C]\longrightarrow[D^{n+1},C]
$$
is a retract of $d$ in the arrow category. On codomains use restriction to one hemisphere and doubling by the fold onto that hemisphere. The domain maps are identities. Thus $a$ is an equivalence.

For clarity, one collapse equivalence propagates to every higher dimension. Write $T_k=[D^k,C]$ and $I=D^1$. For $k\geq0$ the suspension presentation of $D^{k+1}$ gives
$$
 T_{k+1}\simeq [I,T_k]\times_{T_k\times T_k}(C\times C)
$$
using $I\otimes D^k$ with its lids collapsed separately, and the two constant diagrams. With the opposite globe orientation use the corresponding identification of the inner globe with its dual. Under these identifications the next degeneracy is induced by the preceding degeneracy and $1_{C\times C}$, since the top collapse is the suspension of the preceding collapse. These are identities of shapes in $\mathcal C$ transported by the monoidal colimit functor and by $W\otimes -$. Hence all higher degeneracies are equivalences. Finally $d$ factors through restriction $T_{n+2}\to E$ by taking two successive identities. Its inverse therefore gives a universal filler. The last equivalence in the lemma uses $rd=1$. ∎

This proof avoids deducing uniqueness from a choice of filler. It also avoids any inference that a left adjoint preserves monomorphisms.

## 2. The involution

Form the pullback and interchange its factors
$$
  H=E\times_B E,\qquad \sigma:H\longrightarrow H.
$$
It is the cotensor by two copies of $\partial D^{n+2}$ glued along $j$. The swap reverses the comparison path in the homotopy pullback.

**For any split map** $r:E\to B$ **with section** $d$,
$$
  [\sigma]=1\text{ in }\pi_0\operatorname{Aut}(H)
  \quad\Longleftrightarrow\quad r\text{ is an equivalence}.
$$
Indeed precompose the homotopy with $(1_E,dr):E\to H$ using $rd\simeq1$, and project to the first coordinate. This gives $1_E\simeq dr$. In the other direction $H\to B$ is an equivalence and the swap is over $B$. In particular an *unbased* homotopy suffices even in a model with nontrivial higher automorphisms.

Now let $n\geq1$. All the maps in the construction are over $C\times C$ by the outer poles. Fix points $x,y$ and write $M=\operatorname{Hom}_C(x,y)$. Then
$$
  B_{x,y}\simeq[D^{n-1},M],\qquad
  E_{x,y}\simeq[\partial D^{n+1},M].
$$
To see this, use the other suspension presentation, with $A\otimes I$ and the two copies of $A$ collapsed to the poles. A map out of $W$ with poles fixed is a map $W\otimes\iota A\to[I,C]$ whose ends have the prescribed constant values. This is precisely a map into the displayed cotensor of the fibre. The globes and boundaries are suspensions in this convention and the two maps are again restriction and fold. These statements include $n=1$, where the two fibre formulas give $M$ and $[\partial D^2,M]$. Pullback preserves the entire split diagram and the swap.

Consequently the hypothesis of the question is **equivalent** to
$$
  [\sigma_{x,y}]=1\text{ in }\pi_0\operatorname{Aut}(H_{x,y})
  \quad\text{for every }x,y.
$$
The conclusion is equivalent to $[\sigma]=1$. This gives an exact principle with no truncation predicates, quantified over only the displayed shapes and their canonical involutions. Namely, for these swaps, triviality on the point fibres implies triviality on the total object. Over 1–6 any principle sufficient for the question implies this restricted principle, and conversely. This equivalence does not establish independence.

## 3. What is already detected coherently

Let $R$ be the right adjoint of $\iota$, which exists by presentability. It records the ordinary globes with their coherences. There is a canonical equivalence
$$
 R[A,C]\simeq[A,RC]_{\mathcal C}.
$$
Indeed, on testing by $V\in\mathcal C$, both sides give maps $\iota(V\otimes A)\to C$. This is the right-adjoint comparison. It makes no assertion that $\iota$ preserves a limit. The functor $R$ preserves pullbacks, and points of $RC$ correspond to points of $C$ by preservation of the unit by $\iota$.

By §1, $R$ takes every truncated object to an object truncated at the same level. Thus under the hypothesis
$$
  \operatorname{Hom}_{RC}(x,y)\simeq R\operatorname{Hom}_C(x,y)
$$
is $(n-1)$-truncated. The ordinary theorem in $\mathcal C$ gives that $RC$ is $n$-truncated. Applying §§1–2 in $\mathcal C$ gives
$$
  Rr\text{ an equivalence},\qquad [R\sigma]=1.
$$
In particular, for the counit $e_H:\iota RH\to H$ one has $\sigma e_H\simeq e_H$ by adjunction. This is a single coherent homotopy. Merely finding a path for each globe separately would not give it.

The following sufficient hypothesis is independent of the truncation vocabulary.

> For every object $X$, the kernel of
> $\pi_0\operatorname{Aut}_{\mathcal K}(X)\to
> \pi_0\operatorname{Aut}_{\mathcal C}(RX)$
> contains no element of order two.

Only $X=H$ is needed here. Faithfulness of $R$ on the homotopy category suffices, as does epimorphicity of the counit in the homotopy category. These conditions do not ask for a presentation of $X$ as a colimit of globes.

## 4. Permutation groups

There is a larger necessary obstruction than a single hidden symmetry. For a nonempty set $J$ let $H_J$ be the power of $E$ indexed by $J$ in the slice over $B$. In a counterexample **the whole permutation group of** $J$ **embeds** in
$$
  \ker\big(\pi_0\operatorname{Aut}(H_J)\to
              \pi_0\operatorname{Aut}(RH_J)\big).
$$
Indeed, permute factors, using inverse permutations on coordinates for a left action. The image under $R$ is trivial since $RH_J\to RB$ is an equivalence. For a permutation moving $i$, insert $1_E$ in coordinate $i$ and $dr$ in every other coordinate, using the section in the slice. Projection back to $i$ before and after the permutation gives $1_E$ and $dr$. A homotopy between them contradicts §1. The same proof applies to failure of reflection of *any* split epimorphism.

For example it suffices that all these kernels be solvable, by taking just five factors. It also suffices that they be finite, with no uniform bound, by taking a countable power. The two-factor criterion of §3 and the five-factor version are finite diagram arguments.

## 5. An equivalent test using descent over one loop

The swap also gives a way to use item 3 with a finite diagram. Let $S$ be the colimit of a point with one freely adjoined loop of equivalences, the image of the circle. Glue the fibration $H\to\top$ to itself with transition $\sigma$ and write $T\to S$ for the result. All objects over the point are cocartesian fibrations and equivalences preserve their universal cells. One can use the homotopy coequalizer of the two identities of the point, with transitions $1$ and $\sigma$ on the two parallel edges.

The following conditions are equivalent.

* $T$ is equivalent over $S$ to $S\times H$.
* $T$ admits a map over $S$ to $S\times H$ preserving the universal cells and inducing an equivalence at the chosen vertex.
* $C$ is $n$-truncated.

In the second condition descent gives an equivalence $u:H\to H$ and a path $u\sigma\simeq u$. In the coequalizer presentation, the comparison at the identity edge identifies the two vertex maps, leaving the one displayed comparison. Cancel $u$ and use §2. Conversely a path $\sigma\simeq1$ gives an equivalence of descent data with identity vertex maps. Its inverse glues by the same rule. The product fibration has the constant descent data.

Under the hypothesis of the question the transition on **every fixed-pole fibre** gives a trivial family by this argument with $H_{x,y}$ in place of $H$. The identity transition and the swap are also indistinguishable after applying $R$ to the descent data by §3. No preservation of the colimit by $R$ is needed. The outstanding step in this formulation is to construct the one preserving map in the second condition. Checking the fibre over the vertex of $S$ alone would omit the comparison around the loop.

## 6. Separating the two possible failures

Item 5 supplies a largest subobject on which the groupoid condition holds. Call it the cap and write
$$
  U=\operatorname{Sub}(C;\varnothing,n+1).
$$
Assume the point hypothesis. There are two cases.

**If $U\to C$ is proper**, it is a proper mono inducing an equivalence under $R$. Here is the argument, using the generated-globe result in the question only for $D^k$ with $k\leq n$. Those globes are $(n+1)$-groupoidal, so every map from one of them to $C$ factors through $U$ by item 5. For $k>n$ every ordinary $k$-globe of $C$ factors through $D^n$ up to equivalence, by the result about $RC$ in §3. Thus $RU\to RC$ is surjective on components of every globe mapping space. It is monic because $R$ preserves pullbacks. The mapping spaces are therefore equivalent, and globes detect equivalences in $\mathcal C$. A failure in this case requires both this proper mono and the hidden permutations. An example of a proper mono undetected by globes alone would be insufficient.

**If $U\simeq C$**, there is a more specific obstruction to the filler. Write $P=[\partial D^{n+1},C]$ and let $v:B\to P$ be the boundary of the identity $(n+1)$-cell. Since $[D^{n+1},C]\simeq B$ by the cap, gluing the two hemispheres gives
$$
   E\simeq B\times_P B.
$$
Under this identification $r$ restricts to the common $n$-face. It agrees up to homotopy with either projection to $B$. To describe it precisely, regard $P$ as an object over $B$ by restriction to the chosen face, with section $v$. Both copies of $B$ have structure map the identity. The displayed pullback is the loop object of $(P,v)$ in $\mathcal K_{/B}$, with $r$ its structure map and $d$ its unit. Indeed the slice creates limits of this pullback shape, and both maps to $B$ from the hemispheres are identified with the identity by restriction to the chosen face.

Consequently a failure with the cap already present would give a **nonterminal group object in a slice** whose underlying object becomes terminal after applying $R$ over $RB$. Its restriction over any point of $B$ is terminal even in the original model. Such a point has fixed outer poles, so this last assertion follows by pulling back the equivalence $r_{x,y}$ of §2. Thus, given the cap, it suffices that base change to points detect terminality of loop objects in these slices.

## 7. Scope of the reduction

One cannot finish §3 just by observing that $R$ is a right adjoint preserving limits and cotensors. For a check, in the pointwise arrow category with diagonal $\iota$, the right adjoint is evaluation at the source. Take $C=(\varnothing\to D^{n+1})$. There are no points. The source of $H$ is empty and its target swap is nontrivial by §§1–2, since the principal $(n+1)$-cell is noninvertible. This also illustrates why reflection on split maps matters. This category violates item 6 as noted in the question. For instance $(\varnothing\to I)$ and the diagonal $I$ map under tensor to the diagonal lax square by the identity on the target component. The mixed test with left parameter $(\varnothing\to\top)$ sees the noninvertible square despite the absence of points in the first factor. The diagonal lax square is 3-groupoidal, so the target clause with $(p,q)=(2,1)$ fails.

The remaining issue is whether items 3–6 exclude the invisible swaps in §2 under the fixed-pole hypothesis. Descent over a presentation of $\iota RH$ supplies information on that object. Passing from $\sigma e_H\simeq e_H$ to $\sigma\simeq1_H$ requires a cancellation argument on $H$ itself. The full-subobject rule tests membership of points and gives no such cancellation directly.
