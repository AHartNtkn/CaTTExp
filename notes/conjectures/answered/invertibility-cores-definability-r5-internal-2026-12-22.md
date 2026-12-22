# Internalising the sequence. Two finite comparisons remain

**Result.** The external completion assumptions (D) and (F) in the low-cut argument can both be dropped in favour of two specific comparisons of finite terms. Even the sequential colimit in the telescope note can be avoided. The construction below produces a **passing** map $t:T\to Y$ using the finite operations, with the kernel contractions and boundary lifts available before taking a joint quotient. One comparison suffices to make $t$ monic, and a lifting test against a single explicit mono suffices for the boundary operation. I have not derived those last comparisons from the rules.

The finite inputs at cut $d$ are closure of passing maps under finite pseudo colimits in the slice and the boundary assertion $B_d$. Here passing means sending cells through degree $d$ to equivalences. These inputs are the conclusions of the finite parts of the low-cut and boundary arguments, before their completion steps. The construction in this note needs neither a large diagram of passing maps nor compactness of the globes.

## 1. Graded attachment

Write $D=D^d$, $S=\partial D^d$, and $V\subseteq[D,Y]$ for the fixed full restriction on principal cells and positive faces invertible. For an ungraded map $a:A\to Y$ put
$$
 K(a)=A\times_Y A,\qquad B(a)=[S,A]\times_{[S,Y]}V.
$$
Define $F(a)$ by adjoining to $A$ over $Y$ the diagram $B(a)\otimes D$ along $B(a)\otimes S$, and coequalising the two resulting maps from $K(a)$ by a pseudo coequaliser in the slice. These constructions can also be taken in a single colimit with common leg $A$. Let $j_a:A\to F(a)$ be the leg. The two finite inputs show that $F$ preserves passing maps. In particular $B(a)\otimes D\to Y$ passes because its boundary factors through $a$.

Let $N$ be the zero and successor initial algebra. It is groupoidal. Indeed its core carries the restricted operations by functoriality of the core, so initiality splits the core inclusion. The map $[0,s]:\top\amalg N\to N$ is an equivalence by the initial algebra lemma for $\top\amalg -$. Coproducts are disjoint by gluing the identity and the empty fibration over the two legs and using pseudo base change. Base change along maps of groupoids preserves the finite pseudo colimits in use. For the bare criterion, pseudo arrows of a groupoid are equivalent to constant arrows by the interval condition and the product comparison. This gives both variances of the comma equivalence, also in the relative hom tower, where the fibres are again groupoidal. For an object over $N\times Y$ the same change of index is pullback along the product of such a map with $1_Y$.

For $X\to N\times Y$ take
$$
 K_N(X)=X\times_{N\times Y}X,\qquad
 B_N(X)=[S,X]\times_{[S,N\times Y]}(N\times V).
$$
The fixed map uses the constant diagram at the index and the boundary of the $V$ diagram. In the attachment, the index is kept constant along $D$. Write $F_N(X)$ for the analogous construction over $N\times Y$. It is important to apply the constant-index condition even when $S$ is disconnected.

Here is the base change calculation for these expressions. For $n:G\to N$ with $G$ groupoidal, pulling back to $G$ replaces $X$ by $X_n=G\times_N X$ in the formulas with indices in $G$. For $K_N$ this is pullback pasting. For $B_N$ use
$$
 [S,X_n]\simeq [S,G]\times_{[S,N]}[S,X]
$$
and impose the constant $G$ index. For a tensor $L\otimes M$ with $L\to N$ and constant index in $M$, the corresponding identification is
$$
 (G\times_N L)\otimes M\simeq G\times_N(L\otimes M)
$$
for the finite shapes $M=S,D$. Here $L$ is indexed through its projection, constant in the tensor variable $M$. Section 2 proves this formula. All remaining constructions of $F_N$ are pseudo colimits over the base. Thus
$$
 G\times_N F_N(X)\simeq F_G(X_n).
$$
We only assert this change of index **from $N$**. In particular, forgetting the $G$ index need not give the ungraded $F(X_n)$. If $X_n\to Y$ passes, the total $F_G(X_n)\to Y$ still passes. The graded arities map into the ungraded ones by forgetting the common-index condition, and the attachments and coequaliser are finite pseudo colimits over $Y$.

## 2. Change of index for the tensor

First, every map **into** a groupoid is a cocartesian fibration. In (CF-1) the pseudo comma is equivalent to the total object by evaluation at the input. Use the constant-arrow adjoint to source on the pseudo cotensor. The counit uses the minimum connection and the triangle is its identity restriction. In relative homs the base is again relatively groupoidal, so use the same calculation with maximum for the other variance. Indeed its arrow object is the pullback of a groupoidal arrow object with its parameter constrained to be constant. The universal cells are equivalences in the appropriate fibres, preserved by whiskering. In particular every object over a coproduct of groupoids splits into the sum of its restrictions, by pseudo base change, since the coproduct is groupoidal. For the last assertion factor the two legs through the groupoid core and apply the coproduct property to split its inclusion.

The equality test of $N$ can be constructed without a subobject classifier. Write $2=\top\amalg\top$ with labels true and false. Using $N\simeq\top\amalg N$, start with the function $N\to2$ that is true on zero and false on successors. For the successor operation on $2^N$ prepend false, retaining the old function on successors. Initiality gives a comparison $e:N\times N\to2$ with these rows. Let $J$ be the true summand. The diagonal lies in it by induction, since $e(sn,sn)\simeq e(n,n)$ and $e(0,0)$ is true. Here and below induction for a mono into $N$ means giving the zero and successor operations on it and splitting it by initiality.

Over the first projection $J\to N$ the diagonal section is an equivalence. Use the full restriction of $N$ at the indices where that section on the row is an equivalence, the relative map test of item 4. The zero row is a point. The successor row is obtained from the preceding true row by applying successor to its second coordinate, with no point in the zero summand. These assertions hold over generic groupoidal parameters by the coproduct splitting. Thus the row test holds at zero and is closed under successor. Its full restriction is a groupoid since it is mono into $N$, so it can itself be used as the parameter to lift successor. Induction gives all of $N$. Applying the test at $1_N$ proves the assertion. In particular the diagonal is a coproduct summand of $N\times N$.

Now $G\times_N L$ is the true summand of $G\times L$ for the pair of indices. Tensoring on the right by $M$ preserves that coproduct and sends the two index labels to the same labels by projection. There is an identification
$$
 (G\times L)\otimes M\simeq G\times(L\otimes M)
$$
by associativity and the groupoid product comparison. It respects the two indices, hence identifies the true summands. This proves the tensor formula of §1, without assuming preservation of general pullbacks by tensor.

## 3. One finite signature produces the stages

Let $A_0\to Y$ be the admissible globe evaluation. In the slice over $N\times Y$ use the endofunctor
$$
 H(X)=0_! A_0\amalg s_!F_N(X),
$$
where the exclamation marks mean postcomposition of the grade with zero or successor, leaving the $Y$ coordinate unchanged. The notation for $H$ is a description of the algebras. It is unnecessary to allow a colimit as a constructor target.

Indeed an algebra is a single sort $X$ over $N\times Y$ with

* an evaluation $A_0\to X$ at zero,
* a map $i:X\to X$ over successor and the identity on $Y$,
* a cell on $B_N(X)$ with target in the $D$-cotensor of $X$, over the indicated $Y$ diagram at successor, with boundary obtained by applying $i$ to the given boundary,
* an invertible comparison of $i\pi_1$ and $i\pi_2$ on $K_N(X)$ over the successor of the specified kernel comparison.

All arities are finite limits with fixed objects and the permitted cotensors. Reading the sort as $N\times Y$ gives the stated images, including the invertible comparison. The attachment maps and the coequaliser path are precisely the required data by mapping out of the two pseudo colimits. This description is natural for maps and invertible comparisons of algebras. Tensor and pushout occur only in the description of sources by adjunction. Initiality of this signature therefore gives an initial $H$-algebra $X$.

Its structure map $H(X)\to X$ is an equivalence. Apply initiality to the algebra on $H(X)$ obtained by applying $H$ to the structure map. The composite back to $X$ is the identity by initiality and the other composite is the identity by the algebra map comparison. This uses no noninvertible cells between algebra maps. In particular at any $n:G\to N$ with $G$ groupoidal,
$$
 X_0\simeq A_0\quad\text{at the global zero},\qquad
 X_{sn}\simeq F_G(X_n).
$$
The second formula uses the disjoint zero-successor splitting and §1. The map $i$ is the leg of the attachment, with successor grade.

## 4. The total object passes

Use item 4 at $n:G\to N$ to test that $X_n\to Y$ passes. Here are explicit predicates. For $1\le j\le d$ put
$$
 C_j(n)=G\times_N[D^j,X]
$$
where $[D^j,N]\simeq N$ since $N$ is groupoidal. Pull back the fixed full restriction of $[D^j,Y]$ on the invertible principal cells to $C_j(n)$. Test that its inclusion is an equivalence. These are relative map tests stable under reparametrisation. Their conjunction holds precisely when $X_n\to Y$ passes. Indeed $C_j(n)\simeq [D^j,X_n]$ by preservation of pullbacks and the constant-diagram equivalence for $G$. Item 4 detects the equivalence of the inclusion by testing the identity map for factorisation. In particular this tests all groupoidal parameters and does not infer a uniform assertion from global instances.

At zero the predicate follows from soundness of the ordinary evaluation. At successor use §3 and the last observation of §1. As in §2 the full restriction is a groupoid, so induction applies with its own generic index. Evaluate the resulting assertion at $1_N$. **The ungraded total $X\to Y$ passes.**

## 5. The two comparisons

Take the pseudo coequaliser in the slice over $Y$
$$
 t:T\to Y,\qquad T=\operatorname{coeq}(1_X,i).
$$
It passes by finite closure. Let $k$ be the endomorphism on $K_N(X)$ induced by $i$ on both entries and successor on the index. Let $b$ be the analogous endomorphism on $B_N(X)$, using $i$ on the boundary and keeping the prescribed diagram in $Y$. Write $Q(L,j)=\operatorname{coeq}(1_L,j)$, always the pseudo coequaliser. The two finite comparisons are
$$
 Q(K_N(X),k)\longrightarrow T\times_Y T,\qquad
 Q(B_N(X),b)\longrightarrow B(t).                         \tag{*}
$$
Both use the coequaliser comparison on $X$, with its homotopy over $Y$. In the domains the indices are forgotten **after** forming the arities. They need not be fixed by $i$.

**First comparison.** If the first arrow in (*) is an equivalence, $t$ is monic. In fact the diagonal and first projection give a split pair between $(X,i)$ and $(K_N(X),k)$. The endomorphism $k$ is homotopic to $\Delta i\pi_1$ by the last constructor, including its comparison over the common base. The lemma below shows that the induced map on $Q$ is an equivalence. Its composite with the first comparison is the diagonal of $t$. Thus for this construction the first comparison is actually equivalent to monicity. A left inverse of the diagonal does not by itself give monicity of the diagonal in an $(\infty,1)$-category. Thus mere detection of monos by the first comparison has not been shown sufficient.

**Second comparison.** Once $t$ is monic the boundary problem for $t$ is the mono
$$
 B(t)\times_{[D,Y]}[D,T]\longrightarrow B(t).
$$
It suffices that this mono be an equivalence whenever the second arrow of (*) lifts through it. For example the second arrow could be an equivalence or just detect monos. Indeed the successor cell constructor gives the lift after restriction to $B_N(X)$. The comparison along $b$ lifts uniquely by monicity, giving the lift after $Q$. A lift on $B(t)$ has the prescribed boundary by monicity of $t$.

Under these two conditions $T$ is a model of the original ungraded signature, with evaluation provided by the zero constructor. Since $t$ passes, initiality gives soundness of the original term. The lifting rule then follows by the low-cut reduction.

## 6. The split-pair lemma

Suppose $a:L\to M$ and $p:M\to L$ commute with endomorphisms $i,k$ and $pa\simeq1$. Suppose $k\simeq aip$. Then $Q(a)$ is an equivalence. The homotopy for $k$ need not be a chosen homotopy of endomorphism diagrams.

Map into any $Z$. Write $U=\operatorname{Map}(M,Z)$, $V=\operatorname{Map}(L,Z)$, $q=a^*$, $s=p^*$ and $u=k^*$, $v=i^*$. Then $qs\simeq1$ and $u\simeq svq$. We have to compare the homotopy fixed points of the single endomorphisms $u,v$, namely the spaces of a point with a path to its image. Over $(z,\gamma:z\simeq vz)$ the fibre is the homotopy equaliser of the identity and an endomorphism $w$ of $F=\operatorname{fib}_z(q)$. This endomorphism is induced by $u$ followed by transport back along $\gamma$. This description follows by writing out a path upstairs projecting to $\gamma$.

Every fibre of $q$ has a section point. For this argument only the component of $U$ containing $s(z)$ matters. The preimage of that component has just one component, since $q$ is surjective on fundamental groups there by the section. Now $u\simeq svq$ implies that $w$ sends every component to this one, even after path transport. On that component the higher homotopy groups of $F$ inject into those of $U$ by the same splitting in the fibre sequence. The map $w$ kills them, since $u$ factors up to homotopy through $q$ and a change of basepoint still sends the trivial class to itself.

Consequently the homotopy equaliser is contractible. There is a path from the section point to its image, and only that component can contribute. On that connected component the homotopy fibre sequence for paths from $x$ to $w(x)$ gives trivial higher groups since the difference of the identity and the induced zero map is the identity. For components, changing the chosen path by any loop gives the same component because the twisted action $g\cdot h=g h w_*(g)^{-1}$ is transitive when $w_*$ is trivial. This proves the lemma. It avoids requiring the contractions at a stage and its successor to agree strictly.

## 7. Checking the two comparisons in a concrete interpretation

Here is one way to verify (*) without postulating preservation of arbitrary images. Suppose the grading of $X$ and of both arities splits externally over the ordinary natural numbers, with the three totals coproducts of their grades and the shift taking each grade to its successor. Then $Q$ on each of them is the ordinary sequential colimit of those grades. Indeed a map out is a map on each grade with a comparison between consecutive maps. The freely composable string of arrows has no further independent choices. The kernel and boundary grades are the arities of the corresponding grades of $X$ by §1. Thus (*) becomes exactly the two colimit comparisons in the external telescope note. In particular they hold if sequential colimits commute with finite limits and with the single cotensor $[S,-]$. For $d=1$, $[S,-]$ is just a binary product. This test also works by applying a jointly conservative collection of functors preserving the three colimits and identifying the arity diagrams with ones having these commutation properties.

There is no claim of such a splitting for an arbitrary natural numbers object. The finite construction and the two tests themselves are unchanged in the absence of external stages.
