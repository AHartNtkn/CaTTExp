# Right morphisms and invertible cone comparisons

## 1. What can be glued

Use the tensor order in which a constant piece $A$ over an unmarked index
$J$ has oriented colimit $A\boxtimes J$. Write
$$
 L(A,Z)=[A,Z]_{\rm lax},\qquad O(K,Z)=[K,Z]_{\rm oplax},
$$
representing maps $A\boxtimes -\to Z$ and $-\boxtimes K\to Z$
respectively. Plain brackets denote the cartesian internal hom.
Call an arrow in $L(A,Z)$ **strong** if it comes from $[A,Z]$.

There are two distinct readings of Question 3.

* **Yes** for compatible local right morphisms with invertible comparisons
  of the given cones, taken in the ambient mapping objects. The precise
  limit and its proof are in §§3–4. All coherences of the comparison
  are strong, including those on higher cells of the weight. The two
  cones being compared can themselves be lax.
* **No** for a diagram made just of right morphism objects with transitions
  or off-diagonal whiskerings inside that class. The comparison need not
  be typed even at a global identity. Nor does checking just the vertex
  values of the edge comparisons suffice for the first reading (§5).

Here is the typing example. Use $A=I$ and the base $A\boxtimes I$.
Take the diagram on its ends constant at $1$ and constant at $I$.
The connecting lax arrow is the identity functor $A\to I$ under
$L(A,U)(\Delta1,\Delta I)\simeq L(A,I)$ (collapse the ends of a
cylinder). On total categories this is the section
$$
             u:A\longrightarrow A\times I,\qquad a\longmapsto(a,a).
$$
Indeed the two vertex values force this section. It takes the generating
distinguished arrow to an arrow with noninvertible fibre component.
Compare the family with itself. The global identity is cocartesian,
and its two restrictions are identities. The required comparison is
$u\simeq u$. Neither endpoint is an object of the right morphism object
from $A$ to $A\times I$ over $A$. Both are objects of the ambient
all-map hom. More generally, even for two transports $u,v$ there is
usually no map from one **diagonal** hom to the next. One must compare
$v r_x$ and $r_y u$ in a common off-diagonal object.

## 2. Two tests for Gray cylinders

We record the details needed to recognize the strong comparisons. Sources
used here are [Loubaton, v2](https://arxiv.org/pdf/2406.05425v2) (L),
[Gepner–Heine, *Oriented Category Theory*](https://arxiv.org/pdf/2510.10504)
(OCT), [*Fibrations in Oriented Category Theory*](https://arxiv.org/pdf/2607.18418)
(Fib), and [*Colimits in Oriented Category Theory*](https://arxiv.org/pdf/2608.02592)
(Col). A mixed cell means evaluation on the top generator of
$D^p\boxtimes D^q$ at the indicated pair of cells. We always test all
faces as well as the top-dimensional inputs.

**Arrow test.** A positive $n$-cell of $O(I,Z)$ or $L(I,Z)$ is an
equivalence iff its endpoint $n$-cells and its mixed $(n+1)$-cell are
equivalences. In dimension one an inverse square forces invertible
sides. Transport along the sides reduces the square to a filler with
identity sides, where the two inverse equations are exactly those for
the filler. Conversely an inverse of the filler and inverse sides give
an inverse by pasting. For the induction use Fib, Corollary 2.3.24.
The hom between arrows $r,s$ in $O(I,Z)$ has two side variables $a,b$
and a connecting arrow $br\to sa$ in the appropriate hom of $Z$.
It is the pullback of the arrow object of that hom along the two
whiskerings. The dual formula holds for $L$. Equivalences in a pullback
are detected on its factors, and the ends of the connecting arrow
are whiskerings of the side variables. The induction on the connecting
factor gives the test, including the original top mixed cell.

Consequently a positive cell of $L(A,Z)$ is invertible iff its values at
vertices of $A$ and all its mixed cells with positive cells of $A$ are
invertible. For a Gray cube iterate the arrow test, obtaining precisely
the tests on atomic faces. For general $A$ use cube density (Fib,
Theorem 2.2.29) and detection of equivalences in limits. For necessity
at a globe restrict along that globe and precompose it with the cube
collapse obtained by repeated suspension, L, Proposition 2.3.3.6.
The top generator goes to the top generator. The proof also works in
the other order.

**Product test.** A map $A\boxtimes T\to Z$ comes from $A\times T$
iff all its positive-positive mixed cells are equivalences. The space
of factorizations is then contractible. Here are details of the
sufficiency, which is stronger than the epimorphism statement alone.

For $T=I$, L, Construction 3.1.2.1 and Proposition 3.1.3.1 give precisely
this localization. For a marked first input $C$, the underlying marked
cylinder construction replaces $D^n\boxtimes I$ by its $n$-truncation
at each marked $n$-cell. Its only top generator is the mixed cell.
Mapping from that truncation asks that this generator become invertible.
Indeed the cylinder pushout of L, Proposition 2.3.1.10, inductively
presents the globe-cylinder by a single top globe attached to an
$n$-categorical boundary. Inverting the top cell replaces that globe
by $D^n$ up to equivalence, and $n$-categories are closed under
colimits in $V$ (Fib, §2.2). Hence this localization is already
the $n$-truncation. Full marking yields $A\times I$.

For general $T$ it suffices to treat globes, by the Segal presentations
of globular sums, density and separate cocontinuity. Uniqueness follows
from OCT, Theorems 4.1.9–10, so the local factorizations glue. Suppose
$T=\Sigma D$ and the assertion holds for $D$. Pull back along
$D\boxtimes I\to\Sigma D$ and curry the last interval. The resulting
map $A\boxtimes D\to O(I,Z)$ has ends independent of $D$. For positive
cells in $A,D$ its mixed cell is an equivalence by the arrow test.
The sides are degenerate and the filler is the mixed cell for the
$A$ input and the suspension of the $D$ input. Thus it factors through
$A\times D$ by induction.

Uncurry to $(A\times D)\boxtimes I\to Z$. Mark the first input by
$A^\sharp\times D^\flat$. For every marked positive cell the interval
filler is invertible. For an $A$-cell at a vertex of $D$ this is the
original hypothesis on a suspended vertex. A general marked $n$-cell
is a pair $(a,1_d)$ up to equivalence. For $n>1$ it is the horizontal
composite of $a$ at the source vertex of $d$ and $1_d$ at the target
vertex of $a$, inserting the required iterated identities. This uses
only componentwise composition in a product. The property of having
invertible filler is closed under these compositions by Fib,
Proposition 4.3.6, with the tensor order reversed by even duality.
For $n=1$ only the vertex case is needed. L, Proposition 3.1.3.2 now
gives the factorization through $A\times(D\boxtimes I)$. The prescribed
ends still factor through $A$, so collapse them separately to obtain
$A\times\Sigma D$. This proves sufficiency. Necessity follows by projection
to the two factors.

**Interchanging one strong direction.** There is a natural equivalence
$$
 L(A,[I,Z])\ \simeq\
 [I,L(A,Z)]_{\text{full on strong arrows}}.                       \tag{4}
$$
To see it, put both objects inside $O(I,L(A,Z))\simeq L(A,O(I,Z))$.
A $T$-point there is a map $A\boxtimes T\boxtimes I\to Z$. On the
left it must be strong between $A\boxtimes T$ and $I$. On the right
it must be strong between $T$ and $I$ in $L(A,Z)$ and between $A$ and
$I$ at vertices of $T$. By the two tests these are exactly the same
conditions. Explicitly, on a pair of parameter cubes in $A,T$, the
first condition tests the interval against every positive atomic face
of their concatenation. The second tests the faces using a positive
$T$-face, including all simultaneous $A$-faces by the equivalence test,
then the remaining faces at $T$-vertices. Atomic tests suffice by
closure under compositions and whiskering (Fib, Proposition 4.3.6)
and generation of cubes by their faces. Passing to the colimits of
cubes proves (4). This argument never permutes two lax directions.

## 3. The limit to take

Let $R_A(F,G)$ be the right morphism object of the question. For each
parameter $K$ put $G^K=O(K,-)G$. We use the following form of the given
right morphism description
$$
 \operatorname{Map}(K,R_A(F,G))
 \simeq \operatorname{Map}_{[A,U]}(F,G^K).                        \tag{5}
$$
The right side is a **space of strong transformations**. To recall why,
the right cotensor in the left-enriched diagram category is pointwise.
For $P=A(x,y)$ transpose
$P\boxtimes O(K,Gx)\boxtimes K\to P\boxtimes Gx\to Gy$.
Currying in the last slot commutes with all the actions on the left,
so currying the enriched naturality diagram gives the cotensor
property. For ordinary $G$ the action factors through
$P\times O(K,Gx)$, using constant $K$-diagrams in $P$ and preservation
of products by $O(K,-)$. Hence $G^K$ is ordinary and Col, Theorem
2.2.70, identifies the underlying mapping space with the displayed one.
In the cylinder description (5) includes the mixed test at **every**
distinguished input, exactly as stipulated in the question. No change
to the definition of $R$ is made here.

Let $W$ be the marked weight of the given oriented colimit, in the order
with piece first. Use $\mathcal C(Z)$ for the **space** of its coherent
cones to $Z$, i.e. the space of weighted maps from $W$ to
$x\mapsto L(\gamma(x),Z)$. Thus $\mathcal C(Z)$ is computed from the
pieces, actions and weight by Col, Definitions 3.3.3–6. In particular
it is natural in $Z$. Denote the given cones by $c_F,c_G$.

Here is a definition of the compatible families, including all their
higher coherences, using no total category over the glued base. For a
$K$-point use the fibre
$$
 \mathcal D(K)=
 \operatorname{fib}_{(c_F,c_{G^K})}
 \left(\mathcal C([I,U])\longrightarrow
                  \mathcal C(U)\times\mathcal C(U)\right),         \tag{6}
$$
where $c_{G^K}$ is obtained by postcomposition of $c_G$ with $O(K,-)$.
To unpack this prescription, a weight slot on a piece $A$ takes values
in $L(A,[I,U])$. By (4) it is a diagram of **strong arrows on that
piece**, with a strong comparison of the two weight diagrams in
$L(A,U)$. In particular the values on the legs are just (5), hence
local right morphisms with parameter $K$. In a slot with weight $T$
the comparison uses $T\times I$ in $L(A,U)$, with the specified ends.
The product test says precisely that every positive weight cell has
invertible comparison. The cone equations also impose the original
action and marking relations. This describes the hom in the compatible
data, including the off-diagonal comparisons. It is important to impose
these relations on entire diagrams. A list of unrelated choices of
fillers for the generating arrows would lose the higher relations.

For example on an unmarked edge $h:A\to B$ write $u:F_0\to h^*F_1$
and $v:G_0\to h^*G_1$ in $L(A,U)$. Choose local $K$-points $r_0,r_1$
by (5). Their extra datum is a path
$$
       O(K,-)(v)\,r_0\ \simeq\ (h^*r_1)\,u
       \quad\text{in the core of }
       L(A,U)(F_0,h^*G_1^K).                                    \tag{7}
$$
This follows either from (4) at $T=I$ or by writing out the pushout
for the base. By the all-map assertion in §1 of the main answer the
core in (7) is just the space of **all** over-$A$ maps into the
corresponding cotensor. Thus the comparison is invertible in the
ambient object even for a lax transition. At $K=1$ it is the ordinary
invertible comparison $v r_0\simeq(h^*r_1)u$. Marking the index arrow
constrains the original cones as well. It does not change the demand
for invertibility of (7).

## 4. Proof and interpretation on total spaces

The representing property of the oriented colimit gives, naturally in $Z$,
$\mathcal C(Z)\simeq\operatorname{Map}(S,Z)$. Apply it at $[I,U]$ and
$U$, then take the fibre in (6). Cartesian closedness gives
$$
 \mathcal D(K)\simeq
 \operatorname{Map}_{[S,U]}(F,G^K)
 \simeq \operatorname{Map}(K,R_S(F,G)).
$$
All maps are restriction maps. For $K'\to K$, restriction of $K$-diagrams
is a strong natural transformation $O(K,-)\to O(K',-)$, by the
constant-parameter action in §3. Postcompose the comparison by it.
This gives exactly restriction of parameters under (5). Thus the
equivalence holds on the representing objects by Yoneda. In particular
a possible failure of invertibility at a higher distinguished input
cannot go undetected by (6).

For precision about the whiskering in (7), write
$V_KY=A\times_{O(K,A)}O(K,Y)$ for the vertical cotensor over $A$.
In the right morphism description given in the question this is a
cocartesian fibration representing $G^K$. Its distinguished cells have
distinguished ends at vertices of $K$ and invertible mixed cells with
positive $K$-cells. For the detailed proofs of these two facts see
*Right morphism objects and fibrewise oplax diagrams*, Response 2,
§§2–4, equations (3)–(10),
<https://github.com/AHartNtkn/CaTTExp/blob/d20609374d39aa7d08112b3c627a9c4b9467b96c/notes/conjectures/answered/lax-straightening-all-functors-2026-12-22.md>.
In particular the comparison space in (7) is a path space in the
space of maps $E_0\boxtimes K\to h^*E'_1$ over $A$. The adjunction
here uses the **Gray** parameter on the right.

Here is a check that a possibly noncocartesian transport $v$ in (7)
really acts by postcomposition on those cylinders. Denote by $Y$ the
family over $A\boxtimes I$ classifying the transition, with ends $Y_i$.
Transport is the last end of the lift
$$
                Y_0\boxtimes I\longrightarrow Y
$$
starting at the inclusion, with every cell involving the last generator
distinguished. This follows from Fib, Corollary 4.3.15 applied to the
base cylinder. It is also the transport in L, Construction 4.1.3.14
and Corollary 4.1.3.30. Indeed the representing cylinder for the
source in the adjunction of L, Construction 4.1.3.1, is
$Y_0^\flat\otimes I^\sharp$. Its marked cells involving the interval
are exactly the lift tests, and evaluation at the last vertex gives
the arrow.

Put $P=V_KY_0$. Precompose the lift by evaluation to get
$$
              P\boxtimes K\boxtimes I\longrightarrow Y .
$$
It factors through $P\boxtimes(K\times I)$. In fact a mixed cell of
$K,I$ evaluated in $L(P,Y)$ has invertible values and invertible mixed
cells with $P$. All these cells are distinguished by the lift, and lie
over degeneracies because evaluation is vertical in $K$. Apply the two
tests of §2. Now precompose with
$P\boxtimes I\boxtimes K\to P\boxtimes(K\times I)$ and curry $K$.
This gives the distinguished lift for $V_KY$ starting at $P$.
At vertices of $K$ it is the original lift, and every further mixed cell
with $K$ is invertible by the factorization just proved. Its last end
is $V_Kv$. Thus after uncurrying (7) compares
$v\circ r_0$ with $(h^*r_1)\circ(u\boxtimes 1_K)$, where the $r_i$
now denote the cylinders. This verifies the assertion without assuming
a braiding on the Gray tensor.

## 5. What the higher test detects

Take the unmarked arrow of pieces $I\to1$ and its directed triangle
$p\Rightarrow qa$ from the main answer. Use constant point fibres on
the bottom and the fibre $I=(F\xrightarrow{k}G)$ at the apex. Choose
transport $u:I\to I$ the identity functor, regarded as an all-map
transport from the bottom total category to the pulled-back apex
family. It exists by all-map straightening. In the total category there
are distinguished edges $r:o_0\to F$, $s:o_1\to G$ over $p,q$ and
$a:o_0\to o_1$ over the bottom. There is a distinguished 2-cell
$$
                         b:kr\Longrightarrow sa
$$
over the generating triangle. Indeed the cartesian lift with target
$sa$ precomposes by the component $k$ of the base comparison. This
is the ordinary hom-fibration description, or the lifted cylinder of §4
at the bottom edge.

Let $B$ have one object with endomorphism poset $x<e$, multiplication
minimum and unit $e$. Use constant target $\Sigma B$ and the two
cocartesian maps picking its endpoints. A right 1-cell between them is
a functor from the source total category to $B$ sending distinguished
cells to equivalences, by the suspension quotient. On the bottom choose
$a\mapsto e$, and on the apex choose $k\mapsto x$. Both are allowed
local right cells. The two vertex comparisons can be identities
($r,s\mapsto e$). But the image of $b$ would have to be $x\to e$,
which is not invertible. Equivalently (7) would compare the constant
$e$ edge with the $x$ edge over the entire bottom $I$. They cannot be
equivalent, since the only invertible 1-cell of $B$ is $e$ and $x,e$
are distinct in the poset. Thus the failed higher test is exactly a
failed **whole** comparison. It is not an obstruction to the
invertible-cone descent theorem.

There is a related distinction if “every arrow” refers only to
1-generators of a higher index. Take the constant point diagram over
the unmarked $D^2=(f\Rightarrow g)$, so $S=D^2$. Use the source
classifier $S(0,-)$ and the same target and endpoint maps. The two
fibres of the source are $1,I$. The two transports select $F,G$ and
the 2-generator acts by $k:F\to G$. The choice $k\mapsto x$ again
passes both edge tests, now on the **entire** point pieces. At $K=I$
the part of $O(I,\Sigma B)$ with the prescribed endpoints is $B$
by suspension. Hence the comparison for the 2-generator would identify
$x$ with the identity $e$ in $B$. This is impossible. Formula (6)
includes precisely this higher requirement. It also shows why an
interpretation retaining only strong comparisons on the 1-skeleton
would give an incorrect answer.
