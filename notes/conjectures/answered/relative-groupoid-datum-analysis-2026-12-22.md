# One lax cotensor square detects relative conservativity

> **Filed 2026-12-22 after an independent check** (`../../reviews/relative-groupoid-datum-response-2026-12-22.md`: correct). Two wording fixes: (F1) the lemmas use the interval on the left (Campion's 1 ⊗ C), while the kernel writes ΣA as A ⊗ I collapsed; the result holds on both sides, by Campion's dual lemmas or by the odd duality, which fixes the σ_j and k-conservativity. (F2) Lemma 3.13 is cited for the form of the decomposition only; the bound {σ_j, σ_{j+1}} is this response's sharpening, and it is correct.


**Answer to Q1.** Yes, for every $k\ge 1$. One map and one invertible
cell suffice. The objects use only a pseudo pullback and lax cotensors
by two finite globes. **Q2 needs no additional former.** Even Sub can
be omitted.

The key is to test degeneracy in one Gray tensor factor. The other
factor can carry arbitrary directed faces. Varying it recovers every
higher degeneracy, including those missed by pulling back the core of
the base.

## 1. The datum

Work in the inductive $\mathrm{Cat}_\omega$ of the question. Use the
lax cotensor $C_jY=[D^j,Y]$ with
$\operatorname{Map}(W,C_jY)\simeq\operatorname{Map}(W\otimes D^j,Y)$.
Write $d_Y=C(\sigma_k,Y):C_{k-1}Y\to C_kY$ for precomposition with
the collapse. Thus $C_0Y\simeq Y$. For $p:X\to B$ form the comparison
from the upper left corner of the naturality square to the pullback
of the other three corners.

$$
\begin{array}{ccc}
 C_{k-1}X &\xrightarrow{d_X}& C_kX \\
 {\scriptstyle C_{k-1}p}\downarrow &&\downarrow{\scriptstyle C_kp} \\
 C_{k-1}B &\xrightarrow{d_B}& C_kB
\end{array}
$$

$$
 P=C_kX\times_{C_kB}C_{k-1}B,\qquad
 c=\langle d_X,C_{k-1}p\rangle:C_{k-1}X\longrightarrow P .
$$

The comparison in the pairing is cotensor naturality. All pullbacks
and mapping spaces are derived. Ask for precisely

$$
\boxed{\quad s:P\longrightarrow C_{k-1}X,\qquad
       \varepsilon:c\circ s\overset{\sim}{\Rightarrow}1_P .\quad}
$$

All maps used to define $c$ come from the fixed globe map, $p$, and
the limit structure. Both targets are built by the allowed limits.
For $k=1$ this asks for a section up to equivalence of
$X\to [D^1,X]\times_{[D^1,B]}B$, the map sending an object to its
identity arrow over the identity of its image.

**Space of solutions.** Choose a face $i:D^{k-1}\to D^k$ with
$\sigma_k i=1$. Restriction along $i$ after the first projection
gives $r:P\to C_{k-1}X$ with $rc\simeq 1$. Hence any solution gives
$s\simeq rcs\simeq r$, so $c$ is an equivalence. Conversely, the
space of pairs above is the homotopy fibre at $1_P$ of

$$
 c_*:\operatorname{Map}(P,C_{k-1}X)\longrightarrow
      \operatorname{Map}(P,P).
$$

Here an invertible comparison between maps is a path in their mapping
space. In lax hom language this follows by taking the core of the hom,
whose space of objects is the mapping space by the Gray unit law.
When $c$ is an equivalence this fibre is contractible. Allowing $s$ to
vary matters. Prescribing $s=r$ and asking only for a path could leave
a loop space of choices.

## 2. The orthogonality calculation

For a map $f:A\to A'$ write $f\perp p$ when the canonical map

$$
 \operatorname{Map}(A',X)\longrightarrow
 \operatorname{Map}(A,X)\times_{\operatorname{Map}(A,B)}
                              \operatorname{Map}(A',B)
$$

is an equivalence. Mapping $W$ into $c$ and using the cotensor
adjunction gives exactly this map for $f=W\otimes\sigma_k$. Thus
Yoneda gives the first equivalence in

$$
 c\text{ is an equivalence}
 \quad\Longleftrightarrow\quad
 (\forall W)\ W\otimes\sigma_k\perp p
 \quad\Longleftrightarrow\quad
 (\forall j\ge k)\ \sigma_j\perp p.                         \tag{1}
$$

Only the middle test varies $W$ in the proof. There is no $W$-indexed
list of entries in the datum. We prove the second equivalence directly
for arrows, keeping track of the lifting spaces.

Let $\mathcal L$ consist of the arrows left orthogonal to $p$.
It contains equivalences and is closed under composition by pasting
pullback squares. It is closed under colimits in the arrow category
because mapping a colimit into either $X$ or $B$ gives a limit of
spaces, and limits preserve pullback squares. In particular it is
closed under cobase change, which is a pushout of arrows using two
identity arrows.

Write $1=D^0$, $I=D^1$, $E=\partial I=1\amalg 1$, and $\Sigma$ for suspension
with two poles. We use $D^{j+1}=\Sigma D^j$ and
$\sigma_{j+1}=\Sigma\sigma_j$ for $j\ge1$. The Gray tensor preserves
colimits separately. The two pushout formulas below come from Campion,
*The Gray tensor product of $(\infty,n)$-categories*,
<https://arxiv.org/abs/2311.00205v1>, Lemmas 3.8 and 3.6 respectively.
Both are natural in the flagged theory. We use their images under
the colimit-preserving strong monoidal reflector to the inductive
theory (Example 1.29, Theorem 3.14 and Corollary 3.15). We can
construct the arrows $I\otimes\sigma_j$ below before reflection.
The finite gaunt globes are already complete.
The same proof works for the coinductively complete theory with its
own orthogonality test.

### From the square to every level

The class $\mathcal T$ of $f$ with $W\otimes f\in\mathcal L$ for
every $W$ is closed under arrow colimits and contains all identities.
It is closed under tensoring on the left by any object, by associativity.
Campion's suspension formula is

$$
 \Sigma A\simeq (I\otimes A)\amalg_{E\otimes A}E ,
$$

where the map to $E$ forgets $A$. Applied to an arrow $f$ it expresses
$\Sigma f$ as the pushout of the following span of arrows.

$$
 I\otimes f \longleftarrow E\otimes f \longrightarrow 1_E .
$$

Thus $\sigma_j\in\mathcal T$ implies
$\sigma_{j+1}\in\mathcal T$. Starting at $k$ and taking $W=1$
after each step proves the implication. In particular, the two copies
at the ends of the interval are collapsed separately. The resulting
poles can have any images, with no requirement on the intervening
lower-dimensional faces.

### From every level to the square

We need the following elementary consequence of the interval
decomposition. For every $j\ge1$,

> $I\otimes\sigma_j$ can be built from $\sigma_j,\sigma_{j+1}$
> and identities by composition and pushouts in the arrow category,
> up to equivalence.

Here is the construction. It spells out the part of Campion’s
Lemmas 3.12–3.13 needed for relative lifting. Tracking these operations
avoids any assumption that orthogonality to $p$ is closed under
two-out-of-three.

* For $j=1$, factor $I\otimes\sigma_1$ as
  $I\otimes I\to\Sigma I\xrightarrow{\Sigma\sigma_1}\Sigma 1\simeq I$.
  The first arrow is the cobase change of $E\otimes\sigma_1$ along
  $E\otimes I\to I\otimes I$ by the suspension formula. This uses
  two copies of $\sigma_1$. The second arrow is $\sigma_2$.
  The composite is the stated projection by naturality.
* For $j>1$, put $f=\sigma_{j-1}$. Write $\vee$ for concatenation
  at the designated end vertices. The interval decomposition is

$$
 \begin{aligned}
 F(A)&=((\Sigma A)\vee I)\amalg_E(I\vee(\Sigma A)),\\
 I\otimes\Sigma A
 &\simeq F(A)\amalg_{\Sigma(E\otimes A)}\Sigma(I\otimes A).
 \end{aligned}
$$

The two routes in $F(A)$ share their initial and final vertices.
The gluing map into $F(A)$ uses their composites. On $f$ this
expresses $I\otimes\sigma_j$ as a pushout of three arrows.
The arrow $F(f)$ uses two copies of $\Sigma f=\sigma_j$ and
identities. The middle arrow $\Sigma(E\otimes f)$ uses two copies
of $\sigma_j$ glued at their poles. The last arrow
$\Sigma(I\otimes f)$ is obtained by suspending the inductive
construction, so it uses $\sigma_j$ and $\sigma_{j+1}$.
Indeed suspension preserves pushouts, as follows also from the first
formula by commuting pushouts (the constant $E$ diagram on a span
has colimit $E$). Any binary coproduct of arrows in the construction
is a pushout over the identity of the initial object. After suspension
this becomes a pushout over the identity of the two poles. This
completes the induction.

Now suppose $\sigma_j\in\mathcal L$ for every $j\ge k$.
Simultaneously for all such $j$, induction on $n$ gives
$I^{\otimes n}\otimes\sigma_j\in\mathcal L$. The case $n=0$
is the hypothesis. For the step, tensor the construction above on
the left by $I^{\otimes n}$. Both of its input arrows belong to
$\mathcal L$ after this tensoring, and all the operations are preserved.
Finally the Gray cubes generate under colimits (Campion, Example 4.3,
or <https://arxiv.org/abs/2209.09376>, Corollary 2.6, followed by
reflection). Express $W$ as such a colimit and use closure of
$\mathcal L$ under arrow colimits once more. This proves
$W\otimes\sigma_k\perp p$, finishing (1). Thus the space in §1 is
contractible for a $k$-conservative map and empty otherwise.

## 3. Check on the directed counterexample

Take $k=1$ and the walking noninvertible 2-cell $u:f'\Rightarrow g'$
whose image is invertible between directed arrows $f,g$. At $W=I$,
map $I\otimes I$ to $X$ through the quotient
$I\otimes I\to\Sigma I=D^2$ in the base case above, then by $u$.
The two end arrows are identities. The other two are $f',g'$ in
the order fixed by the tensor, and the square carries $u$.
Downstairs $p(u)$ factors up to equivalence through $\sigma_2$,
so the square gives a point of $\operatorname{Map}(I,P)$.
An upstairs factorization through $I\otimes\sigma_1$ would make
the square cell invertible, since that projection sends it to an
identity. Thus the comparison already fails on arrows of $P$.
Neither $f$ nor $g$ had to be invertible.

This settles the semantic datum for a map, whether it presents a
based sort or an operation. The proof uses only the stipulated
orthogonality definition of relative conservativity. It does not
require a new mark or a recursive rule in the datum.
