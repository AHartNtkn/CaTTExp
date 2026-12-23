# The relative Gray cylinder in the kernel

**Claim (E32, S59).** In the two-tier kernel of the summary sheet,
retain both variances of transport and of descent for preserving maps.
Omit **all** instances of (DESC-univ), including the pushout instances.
Then the relative cylinder formula C2 holds over a variable base, and
(DESC-univ) follows for every finite index context at full marking.

More explicitly, for any cocartesian $p:E\to B$, the comparison
$$
 E\otimes I\longrightarrow (B\otimes I)\times_B E
$$
is a localisation at the vertical mixed cells. In kernel terms a map
out of the source must be pseudo on the fibre over a generic point
of $B$. This is a hypothesis in context, stable under substitution.
It does not suffice to test the closed points one can name.

The reference here is set B with the fibration types, as in §7 of
the following sheet. The proposed reduced calculus that also removes
transport and descent is outside the claim.

<https://github.com/AHartNtkn/CaTTExp/blob/6b865478ae73cac6528c53a6f06a170386f8e6c8/spec/kernel-summary.md>

This is a paper derivation at the level of the kernel schemes, pending
independent review. It uses the existing collage and point-detection
lemmas. It requires neither cellular induction on the base nor a
calculation of the homs of a general cosieve pushout.

There are two different uses of an interval.

* An arbitrary map of fibrations over $S$ can be **encoded** by a
  fibration over $S\otimes I$ with specified ends. This gives the
  pushout case of universality in §1.
* To **map out of** the pullback cylinder, split a crossing in the base
  at its middle object. Lift just the first leg in the total space.
  Moving the splitting past a source action costs one vertical
  naturality square. This gives C2 in §§2–5.

## Conventions and inputs

Write $I=D^1$ and $[I,X]$ for the lax arrow object, so a map
$W\to[I,X]$ is a cell between maps $W\to X$, represented on $W\otimes I$.
Write $ba$ for first $a$, then $b$. The filler of a square from $h$ to
$h'$ with sides $a,b$ runs from $bh$ to $h'a$. All pullbacks have
invertible comparisons. Equalities of pasted cells below include the
unit, composition and pullback comparisons.

Use mapping **spaces** as shorthand for maps, invertible comparisons
and their higher invertible comparisons. An equivalence of such spaces
below uses the indicated lifting rows at each required finite level.
In particular taking a fibre means keeping the specified identification,
including its compatibility on comparisons. Contracting a variable
together with an invertible identification is (ind) or (CYL-ind).
No classifier or object of all fibrations is needed.

The argument uses the following results from chapters 2–8 and the
retained rules of §9.2.

1. The comma calculation and its two variances. A lax comma is cartesian
   over its first input and cocartesian over its second. Precomposition
   and postcomposition give the actions. See *The fibration lemmas under
   the k-core theorem*, Lemma 1.
2. (COLL) and the collage of a bifibration, recalled in §2. See *Objects
   over an arrow, and equivalences tested at points*, §§3–4.1. The proof
   uses (EQ-pt), FULL at the interval, the comma certificates, transport,
   and descent on the presented collage and its marked attachments.
   Below we give the end-fibre calculation by cartesian descent.
3. The derived family test (GLB) of §3.9, in §5 only. The version
   using FULL is *What (G-abs) is still needed for*, §5, Corollary 3.
   Section 4 already gives the epimorphism needed for (DESC-univ)
   without this test.
4. Lemma N of *Directed J from transport along lax cells, at every
   level*, §1.1, for the naturality of a distinguished lift.
   Its certificate uses the transport and
   hom clauses, independently of universality. We specify the use
   below because the pointwise lift property alone would leave a gap.

## 1. Ordinary pushouts from descent on invertible comparisons

Let $\mathcal F(S)$ denote just the core of the fibration context.
For $S$ a pseudo pushout $S_1\amalg_{S_0}S_2$, restriction exhibits
$\mathcal F(S)$ as the pullback of the three cores. Indeed (DESC₀)
glues the objects, and $(\mathrm{DESC}_{k+1})$ on invertible data, with
(LIFT-inv), gives the comparisons and their uniqueness at successive
levels. At the two marked legs the datum is an equivalence with the
pullback. Eliminating the duplicate middle object leaves a single
identification on $S_0$. The same argument gives products for discrete
indices, including the empty one.

For fibrations $X,Y$ over $S$ there is a natural identification
$$
 \operatorname{Map}_{/S}(X,Y)\simeq
 \operatorname{fib}_{(X,Y)}
 \big(\mathcal F(S\otimes I)\to\mathcal F(S)^2\big).
 \tag{1}
$$
Here the left side includes **all** maps of total spaces over $S$.
Use the one unmarked arrow with constant diagram $S$. Its descent
objects are two fibrations and any map between them over $S$. With the
ends identified, the remaining datum is exactly that map. An equivalence
of triples consists of equivalences on the two ends and an invertible
square. Relative to the ends this gives an invertible comparison of
the two maps. The same elimination at the next level gives comparisons
of those comparisons. These uses of descent all have preserving
components, even when the map in the triple does not preserve lifts.
The identification is given by restriction and transport, so its
base-change comparisons are (tr-nat), with higher compatibility by
uniqueness of lift comparisons. One need not choose natural inverses
to gluing.

Tensoring the pushout with $I$ gives a pushout by the residual
adjunction. Apply the preceding core calculation to both rows of (1)
and commute the fixed-end fibre with the pullback. Concretely, glue the
three cylinder fibrations by their equivalence on the overlap, then
identify both glued ends with $X,Y$ using descent for the ends. This
gives the map and its specified comparison on the overlap. Applying
the same construction to invertible comparisons gives uniqueness.

Take $X=E$ over $S$ and $Y=S\times Z$. It follows that maps $E\to Z$
are precisely maps from the restricted totals agreeing by an invertible
comparison over the middle total. Hence
$$
 E|_{S_1}\amalg_{E|_{S_0}}E|_{S_2}\longrightarrow E
$$
is invertible. Explicitly, take $Z$ to be the displayed pushout and
glue its legs by (1). One cancellation follows from uniqueness for the
pushout, the other from uniqueness in (1) with $Z=E$. The same proof
works for coproducts. This proves the finite base-change calculations
used below for an **existing** fibration. For a glued one, first
identify its restrictions by the comparison in (DESC₀). The dual
argument reverses the transport arrow and interchanges the fixed ends.

## 2. Crossings of a Gray cylinder

**Which descent clauses the collage calculation uses.** At every
marking use the preserving-map clause of $(\mathrm{DESC}_{k+1})$.
In particular its filler carries the preserving structure. This is
the part of (DESC-cc) used below, also at a partial marking. There is
no appeal to the stronger assertion about a filler previously chosen
by descent for all maps. For the two marked attachments one only
compares fibrations *already defined* over the localisation. The
transports at the inverted cells are invertible. A preserving
comparison compatible before the attachment is compatible after it,
by taking mates along those equivalences. Its extension is unique
by cancelling the same equivalences. This is the preserving case
of the localisation step in the proof of (COLL).

For clarity, evaluation at the end $1$ over $I$ has a right adjoint.
For $X$, take the cartesian fibration $T_X$ with fibres $\top,X$
and transition $X\to\top$ by negative (DESC₀). Maps from $q:A\to I$
into $T_X$ over $I$ correspond by directed Yoneda to preserving maps
from the incoming comma $1_I\downarrow q$. Here one uses (DJ-sec)
and (DJ-uni) with the parameter $A$. Extend the map on the identity
section by cartesian transport along the comma cell. The canonical
arrow to the section projects to an identity on $A$, so the same
naturality calculation as for a single object applies. The resulting
map preserves the lifts, and (tr-lift) along that canonical family
extends invertible comparisons from the section uniquely. The comma
has fibre $A_1$ at $1$ since the only arrows out of $1$ in $I$ are
identities. Descent for preserving maps over the arrow now leaves
just a map $A_1\to X$. All data at $0$ land in $\top$.

Apply this to $A=B\otimes I$. A map to $T_X$ over $I$ consists of
the unique initial-end map, a map $B\to X$, and a lax family between
them over the interval generator. By cartesian (tr-lift) this last
choice is equivalent to a vertical family at the initial end, hence
contractible. This proves $(B\otimes I)_1\simeq B$ by restriction
along the end inclusion. The other end is dual. This calculation
avoids any assumption on pushouts in the category of fibrations.

**The presentation.** For $T\to I$ let $L,R$ be its ends and
$H_T=L\times_T[I,T]\times_T R$ its object of crossings. Recall the
presentation in (COLL). For a bifibration $H$ over $L,R$, attach
$H\otimes I$ at its two ends by $s:H\to L$, $t:H\to R$. Denote the
resulting family of arrows by $j_h$. Invert the two action fillers
$$
 j_{ha}\Rightarrow j_h i_0a,\qquad
 i_1 b\,j_h\Rightarrow j_{bh}.
 \tag{2}
$$
Here $a$ precedes a crossing and $b$ follows it. Inversion is on the
**whole families** over $[I,L]\times_L H$ and $H\times_R[I,R]$,
respectively. In this notation $ha,bh$ mean the two actions on $H$.
The fillers are the naturality cells at the canonical action arrows
$ha\to h$ and $h\to bh$. Call this presentation $K(H)$.

The two results used are $K(H_T)\simeq T$ by evaluation, and
$H\simeq H_{K(H)}$ by $j$ for a bifibration with commuting actions.
In the latter assertion the crossing calculation is over the ends.
One way to recall it is to glue the outgoing comma from $L$ using
$[I,L]$ over $L$, $H$ over $R$, and $(a,h)\mapsto ha$ over the
crossing family. The two required invertibilities over the attachments
are associativity of the first action and its commutation with the
second. The map to the free outgoing comma evaluates at $j$. Its
inverse extends the identity section by directed Yoneda. The composite
on the free object fixes that section. On the glued object it fixes
the free part over $L$, and sends $h$ to $h1\simeq h$ over $R$,
compatibly by the same transport. Descent for preserving maps compares
the composite to the identity. This is the bifibration calculation
of the cited §4.

**Cylinder calculation.** Write $j_x:x_0\to x_1$ for the generating
family of $B\otimes I$. The ends are $B,B$ by the interval end-fibre
calculation. There is an equivalence over $B\times B$
$$
 D=[I,B]\times_{t,B,s}[I,B]\ \simeq\ H_{B\otimes I},\qquad
 (l\xrightarrow{u}x\xrightarrow{v}r)\longmapsto v_1 j_x u_0.
 \tag{3}
$$
The projection to $[I,B]$ induced by collapse is $vu$. The middle
object varies in **all of $B$**. In particular a map $W\to D$ is a
pair of composable lax cells between maps $W\to B$.

To prove (3), $D$ is a comma over the first end by grouping $(x,v,r)$,
and a comma over the second by grouping $(l,u,x)$. Its actions
precompose $u$ and postcompose $v$, independently. They commute with
the unit and associativity comparisons as families, also on homs by
the comma calculation. Thus the bifibration calculation applies.
The following maps exhibit $K(D)\simeq B\otimes I$.

* The map to the cylinder uses the displayed paste in (3). The two
  action squares have invertible fillers by associativity and units.
  For example the first changes $u$ to $ua$ and is constant on $x,v$.
  The naturality of $j$ on that change is its naturality at an identity.
* The map back uses the ends and $x\mapsto j_{(1_x,1_x)}$ in $K(D)$.
  The cylinder composite cancels by units. For the other composite,
  apply (2) first to the source action by $u$ on $(1_x,1_x)$, then
  to the target action by $v$ on $(u,1_x)$. This compares the whole
  family at $(u,v)$ with the paste through the middle. These are
  substitutions of maps **from $D$** into the two parameter objects
  in (2). They give an invertible comparison on the attached cylinder
  with identity end comparisons. It extends over the two inversions
  by uniqueness of factorisation through a marked disk.

Taking crossings gives (3), with the indicated projection and actions.
In particular no assertion about generators of an unspecified base
enters this calculation.

## 3. Splitting a crossing in the pullback

Fix $p:E\to B$ cocartesian. Set
$$
 P=(B\otimes I)\times_B E,\qquad c:E\otimes I\to P.
$$
Both ends of $P$ are $E$. Write $k_m$ for the crossing in $P$ given
by $(j_{pm},1_m)$, so $k$ is the family classified by $c$.
Since the lax arrow object preserves limits, (3) gives
$$
 H:=H_P\simeq D\times_{[I,B]}[I,E].
 \tag{4}
$$
Its universal data, as cells between maps **out of $H$**, are
$$
 h:e\Rightarrow e',\quad u:pe\Rightarrow x,\quad
 v:x\Rightarrow pe',\quad ph\simeq vu.
$$
The last identification is part of the data. The source action by $a$
replaces $(u,v,h)$ by $(u\,pa,v,ha)$, and the target action by $b$
gives $(u,pb\,v,bh)$. These formulas include the canonical squares
of the actions. This follows by applying both projections of the
pullback to composition and using the action identification in (3).

Here is the lifting fact needed twice. Over any parameter $W$, let
$\lambda:e\Rightarrow m$ be a distinguished lift over $u$ and let
$v$ follow $u$. Then
$$
 (-)\lambda:\{w:m\Rightarrow e'\text{ over }v\}
 \longrightarrow \{h:e\Rightarrow e'\text{ over }vu\}
 \tag{5}
$$
has the lifting property on cells, including comparisons relative to
a given factorisation. Indeed lift $v$ from $m$ by $\nu$. The two
maps from vertical factors out of the end of $\nu$ given by
precomposition with $\nu$ and $\nu\lambda$ have (tr-lift),
since both families are distinguished by (tr-mark) and (tr-comp).
Their triangle commutes by associativity. Cancel the first map to
obtain (5). In particular two factors of the same $h$ are compared
by an invertible cell compatible with the specified triangles, by
the next lift and (LIFT-inv). This is the derived (tr-lift⁺).
It applies to lax families and is stable under substitution.

Over $H$ take the distinguished lift $\lambda:e\Rightarrow m$ of
$u$ and use (5) to find $w:m\Rightarrow e'$ over $v$ with
$w\lambda\simeq h$ over the prescribed comparison. Hence evaluation
of the universal crossing in $P$ has the factorisation
$$
 \operatorname{ev}_H\simeq i_1w\ k_m\ i_0\lambda.
 \tag{6}
$$
Indeed its projection to $B\otimes I$ is (3), its projection to $E$
is the triangle just constructed, and their agreement after collapse
is the relative clause of (5). In particular (6) holds over the full
object $H$, without choosing a splitting separately for each point.

## 4. The universal property with one family of marks

Let $V=B\times_{[I,B]}[I,E]$ using identity arrows, and
$d:s\Rightarrow t$ its universal vertical arrow. For a map
$E\otimes I\to Z$ write $F,G:E\to Z$ for its ends and
$\theta:F\Rightarrow G$ for its cell. Write
$$
 N_\theta(d):Gd\,\theta_s\Longrightarrow\theta_t\,Fd
 \tag{7}
$$
for the naturality cell, a cell between cells of maps **out of $V$**.

**Proposition.** The comparison $c$ is the localisation making (7)
invertible. In particular it is epi, in the sense that restriction on
mapping spaces has empty or contractible fibres.

Necessity follows directly in $P$. For $k$ the two projections of
(7) are the naturality at an identity in the base and the naturality
of an identity in $E$. They are invertible on the parameter $V$.

For sufficiency, suppose (7) invertible. On $K(H)$ take $F,G$ on
the ends and assign to the crossing the family
$$
                    Gw\,\theta_m\,F\lambda.
 \tag{8}
$$
We must check the **actual** action fillers (2) of this assignment.
An abstract isomorphism between their ends would not do.

Let $z$ be either canonical action arrow as a cell between maps
from the corresponding parameter $Q$ to $H$. Write subscripts $-,+$
for restriction to its source and target. There is an actual middle
arrow $d_z=mz:m_-\Rightarrow m_+$ over $1_x$. We claim that
$$
 N_\lambda(z):d_z\lambda_-\Rightarrow\lambda_+(ez),
 \qquad N_w(z):(e'z)w_-\Rightarrow w_+d_z
 \tag{9}
$$
are both invertible over $Q$.

First $N_u(z)$ is invertible by (4). It is the canonical composition
comparison for the source action and the identity for the target
action. Lemma N says that for a distinguished family $\lambda$ over
$u$, invertibility of $N_u(z)$ as a family implies that of
$N_\lambda(z)$. The important input is the naturality clause of
(tr-mark). In the certificate for Lemma N, at a point one has a
distinguished lift over an equivalence. At a further arrow $\beta$
of the parameter the top cell is the naturality of $N_\lambda$ at
$N_z(\beta)$, up to invertible composition comparisons. The latter
argument has fixed ends in the hom calculation. The same identity
for $u$ supplies the base invertibility, giving the dual instance
of the certificate. It concludes distinguishedness for the terminal
fibration, then (tr-cc) gives invertibility. Merely applying (tr-cc)
inside a hom fibration with varying ends would be invalid.

Second, naturality of the triangle $w\lambda\simeq h$ identifies
$N_h(z)$ with the paste of $N_w(z)$ whiskered by $\lambda_-$ and
$N_\lambda(z)$ whiskered by $w_+$. This paste is invertible because
$z$ is an action arrow. Cancel the second factor. The remaining
whiskering reflects invertibility by (5) at $\lambda_-$. Indeed
$N_v(z)$ is invertible by (4). In the fibre over the base of
$w_+d_z$, take the right side with its given identification and
the left side with the identification supplied by $N_v(z)$.
This makes $N_w(z)$ a relative cell. Its whiskering is invertible
in the corresponding fibre since its total and base comparisons
are invertible, by (LIFT-inv) for the pullback. Lift the inverse
and both cancellations by (5), then forget the identifications.
This proves (9) for the actual squares, with no choice of new squares.

* **Target action.** Work over $H\times_E[I,E]$ with last arrow $b$.
  Here $ez=1$, so $d_z\lambda_-\simeq\lambda_+$. Both lifts are
  distinguished over the same $u$. Thus $d_z$ is invertible by
  (tr-cc) and the uniqueness in (5). It follows that $N_\theta(d_z)$
  is invertible by (INV-fac). The other two factors in the filler of
  (8) are images of (9).
* **Source action.** Work over $[I,E]\times_E H$ with first arrow
  $a:e_-\Rightarrow e$. Denote the splitting for $ha$ by
  $\lambda_-:e_-\Rightarrow m_-$ and $w_-$. The cell
  $\lambda a$ lies over $u\,pa$. Write $d_a=d_z$. By (9) we have
  $$
    d_a:m_-\Rightarrow m\text{ over }1_x,\qquad
    \epsilon:d_a\lambda_-\simeq\lambda a.
  $$
  No invertibility of $d_a$ is claimed. The second comparison
  in (9) gives $w_-\simeq w d_a$.

  Consequently the source filler for (8), from the value at $ha$
  to the value at $h$ precomposed by $Fa$, is
  $$
  \begin{aligned}
    G w_-\,\theta_{m_-}\,F\lambda_-
    &\simeq Gw\,Gd_a\,\theta_{m_-}\,F\lambda_-\\
    &\overset{Gw\,N_\theta(d_a)\,F\lambda_-}{\Longrightarrow}
       Gw\,\theta_m\,Fd_a\,F\lambda_-\\
    &\simeq Gw\,\theta_m\,F\lambda\,Fa .
  \end{aligned}
  $$
  The middle arrow is invertible by substitution into (7), since
  $d_a$ gives a map of the whole parameter to $V$.

In both calculations, applying a family of arrows to a square means
whiskering its naturality cell. Naturality of a composite pastes the
squares of the factors. This follows by the two layerings of composition
inside the hom on the parameter, with invertible unit and associativity
comparisons. The directed interchange across $E$ in the second
calculation is exactly the displayed $N_\theta(d_a)$. We have not
replaced it by an inverse or assumed it to be a coherence.

Thus (COLL) gives a map from $P$. On $k$ the splitting has
$u=v=1$ and $h=1$. Over the entire parameter $E$, $\lambda$ is
invertible by (tr-comp) at identities and $w\lambda\simeq 1$.
So $N_\theta(\lambda)$ is invertible by (INV-fac). Whisker its
inverse by $Gw$ to reduce (8) to $\theta$. Conversely, starting with a map
from $P$, (6) identifies its crossing family with (8) formed from
its restriction. These comparisons fix the two ends.

To make the uniqueness argument explicit, form the single pushout
$$
 M=(E\otimes I)\amalg_{V\otimes D^2}(V\otimes I),
$$
where the attaching map is (7) for the universal cylinder. The
other leg tensors the collapse $D^2\to I$ with $V$. In the kernel
an invertible cell gives an identification of its two sides, so by
path induction it factors through the collapse up to identification.
Conversely a factorisation gives an invertible cell. Restriction
is monic since a section of the collapse recovers the factor and
the space of the two sides together with their identification
contracts onto the first side. This is the collapse test of
*The fibration lemmas under the k-core theorem*, §5, step 1.
Hence maps and invertible comparisons
between maps out of $M$ are determined on the unmarked piece, with
the stated mark for existence. Necessity gives $M\to P$. Apply (8)
to the universal marked map into $M$ to get $P\to M$. The calculation
on $k$ gives the cancellation on $M$ by this pushout property.
Equation (6) gives the cancellation on $P$ by the corresponding
property for the two marked attachments of $K(H)$. This constructs
both inverse witnesses without a natural choice of splitting for
every target. In particular it proves the asserted epimorphism.

## 5. From the fibres to the universal family

For the fibrewise statement of C2, suppose that for a generic point
$y:\top\to B$ the restriction of $\theta$ to $E_y$ is pseudo.
This is the kernel's fibre mixed-cell test, equivalently factorisation
of the restricted map through $E_y\times I$ by (C1′). Necessity
also follows from the map $E_y\times I\to P$. We prove (7).
This step matters because $V$ has arrows along which the base moves.

Use the family test on (7). At a point of $V$ the claim follows from
the fibre hypothesis. Take now a generic map $\Sigma A\to V$.
Write out its data on the two poles and on the suspended family. It
gives two vertical arrows $d_0:e_0\to e'_0$ and $d_1:e_1\to e'_1$
over $y_0,y_1$, and in the hom on the parameter $A$ a square
$$
 a:e_0\Rightarrow e_1,\qquad b:e'_0\Rightarrow e'_1,\qquad
 \phi:b d_0\Longrightarrow d_1 a .
$$
The poles in these formulas are constant on $A$. Both $a,b$ lie over
the same lax family $u:y_0\Rightarrow y_1$, and $\phi$ lies over
the identity of $u$. This is the comma hom formula applied to
$[I,E]$, pulled back along the identity-arrow inclusion of $B$.

The restriction of (7) is invertible if its pole cells and its
transversal cell on $A$ are invertible, by the suspension presentation
and (LIFT-inv). The pole cells are known. The transversal is the top
mixed cell of $\phi$ with $\theta$, up to invertible comparisons.
To see the order, evaluate on $A\otimes I\otimes I\otimes I$,
with directions the suspended arrow, the vertical arrow and $\theta$.
Taking the naturality of (7) uses the last two directions first.
Taking $\phi$ uses the first two first. Both give the same top
generator. The comparisons on composite edges are composition
coherences. The directed naturality squares on the remaining faces
are in the boundary, with no need to invert $N_\theta(a)$ or
$N_\theta(b)$. This is the same cube identity as (P) of Lemma N.

Choose a distinguished lift $\ell:e_0\Rightarrow n$ over $u$ on
$A$. Apply (tr-lift) at $\ell$ to **both sides of $\phi$ and to
$\phi$ itself**. We obtain
$$
 b d_0\simeq r\ell,\qquad d_1 a\simeq s\ell,\qquad
 \phi\simeq\xi\ell,\qquad \xi:r\Longrightarrow s ,
$$
where the last comparison includes the first two. Here $n$ lies
over the constant $y_1$, and $r,s,\xi$ are vertical at that same
constant. Thus $\xi$ is a cell between cells of maps $A\to E_{y_1}$.
Its mixture with $\theta$ is invertible by (PS-fac) in that fibre.

For precision, in the hom on $A$ naturality at $r\ell$ is the paste
$$
 Gr\,G\ell\,\theta_{e_0}
 \overset{Gr\,N_\theta(\ell)}{\Longrightarrow} Gr\,\theta_n\,F\ell
 \overset{N_\theta(r)\,F\ell}{\Longrightarrow} \theta_{e'_1}\,Fr\,F\ell .
$$
Replace $r$ by $s$ for the other paste. Mixing $\xi\ell$ with
$\theta$ compares the first steps by the inner interchange of
$G\xi$ with $N_\theta(\ell)$ and the second steps by the mixture
of $\xi$ with $\theta$ whiskered by $F\ell$. The former is invertible by
the **inner** interchange rule of chapter 2, even for a lax
$N_\theta(\ell)$. Changing the two composites back by the indicated
invertible triangles adds only invertible mixed comparisons by
(INV-fac). Thus the transversal is invertible on all of $A$.
This proves the suspension test and hence (7).

Sections 4 and 5 give C2 with exactly the fibre condition, uniformly
in $p$. At $B=\top$ this gives the product test, and at $p=1_B$
every vertical arrow is an identity up to equivalence and the
comparison is the identity. For the negative example with split
diagrams in the abstract question the family test cannot be imported.
In particular its chosen $D^2$ is not $\Sigma I$.

## 6. Higher indices need only epimorphisms

Call $q$ epi if precomposition into every target is a monomorphism
on mapping spaces. Equivalently the fold of the pseudo pushout of
two copies of its target along $q$ is invertible. This equivalence
uses the diagonal test on mapping spaces, or the two cancellations
for the fold. We use two closure properties.

* $q\otimes I$ is epi whenever $q$ is, by currying.
* Composites, finite coproducts and pushouts of epis are epi. For colimits take
  the limit of the diagonals of the restrictions on mapping spaces.
  Equivalently the fold commutes with colimits by two applications
  of the pushout property.

For $K$ put $P_K=(B\otimes K)\times_B E$ and let $c_K$ be the
comparison from $E\otimes K$. The unit case is the identity. We have
$$
 E\otimes K\otimes I
 \xrightarrow{c_K\otimes I} P_K\otimes I
 \xrightarrow{c_I(P_K\to B\otimes K)} P_{K\otimes I}.
$$
The composite is $c_{K\otimes I}$ by pullback pasting. The second
map is epi by §4 at the base-changed fibration. Hence the property
propagates through right tensoring with $I$. It propagates through
finite coproducts and pushouts in $K$ by §1 applied to the pullback
along $p$, and cocontinuity of the two tensor functors. The kernel
presentation
$$
 D^{n+1}=(D^n\otimes I)\amalg_{D^n\otimes\partial I}\partial I
$$
and the boundary pushouts now give the claim at every required
$D^n$ and $\partial D^n$, including the empty boundary. This is
induction on a numeral. It requires no enumeration of cells of $B$
and no assertion that tensoring preserves a specified set of marks.

## 7. The comparison of (DESC-univ)

Take the full marking on $\Gamma$. Write $S$ for the colimit of the
bases and $G\to S$ for the glued fibration. We use its restrictions,
identified with the given data by (DESC₀). For a variable $v$ of
dimension $d\ge1$ from $x$ to $y$, put
$$
 B_v=\gamma(x)\otimes D^{d-1},\qquad
 P_v=B_v\times_{\gamma(x)}E_x,\qquad
 c_v:E_x\otimes D^{d-1}\to P_v.
$$
Use $\partial$ to denote the analogous boundary objects and map.

Here is the mapping calculation for a target $Z$.

1. Present $S$ by adding the variables of $\Gamma$ successively.
   At $v$, let $S'$ be the previous colimit and put
   $K=B_v\amalg_{\partial B_v}B_v$. The two maps into $S'$ and
   their boundary identification give $K\to S'$. The new colimit
   is $S'\amalg_K B_v$ using the fold. Indeed the remaining datum
   of a cocone is a path between those two maps relative to the
   whole boundary. Full marking makes this a path on $B_v$ itself.
   The proper transversal faces are pastings of the earlier marked
   cells and the top is marked, so (LIFT-inv) on the globe gives
   the whole invertible cell. At $d=1$ this is the ordinary
   coequaliser presentation and also allows loops.
2. Apply §1 to the two pushouts and the starting coproduct. On the
   first copy of $B_v$ the restricted total is $P_v$. On the other
   it is $\gamma(v)^*E_y$, identified with $P_v$ by the transport
   along the invertible cocone cell. That transport is an equivalence
   by (tr-comp) with the inverse cell. The induced identification
   agrees with the lower ones on $\partial P_v$ by (tr-nat).
   After eliminating the redundant map on the fold target with one
   of its endpoint identifications, the new datum for a map $G\to Z$
   is a path on $P_v$ between
   $$
                 r_x\operatorname{pr}_E
                   \quad\text{and}\quad r_y E_v ,
   $$
   extending the already given boundary path. Here $r_x:E_x\to Z$
   and $r_y:E_y\to Z$ are the vertex maps. One can compute each
   stage with the restriction of the final fibration along the
   partial colimit's map to $S$. No fibration is reconstructed
   from a conjectural formula for its total space.
3. For $C=\operatorname{colim}_\Gamma[E]$ the corresponding path
   is between the same maps **precomposed by $c_v$**, as in the
   statement of (DESC-univ). Both endpoints therefore already
   extend. By §6, restriction by $c_v$ is an equivalence on the
   path spaces between these two endpoints. The same holds for
   $\partial c_v$. Taking the fibre of restriction to the prescribed
   boundary gives the relative equivalence. This keeps the single
   identification on the entire boundary, including the agreement
   on overlaps. The comparison on the earlier variables is the
   induction hypothesis.

Thus restriction by the actual map $C\to G$ is an equivalence
on maps into $Z$ with their invertible comparisons. For an explicit
inverse take $Z=C$ and extend the identity. The first cancellation
is the given comparison. At $Z=G$ lift the resulting identification
on $C$ between the restrictions of the other composite and the
identity. This is the second cancellation and gives the required
inverse evidence.

The total dual gives the cartesian statement, reversing the interval
and the roles of the two actions together. The argument uses both
variances in the collage lemma. It does not derive one variance from
the other.

**Dependency check.** Section 1 uses descent for objects and invertible
comparisons on two presentations, with no total-space rule. Sections
2–4 use only that result, the arrow collage, transport and the two
marked attachments. Section 6 uses §§1 and 4. Section 7 uses §§1
and 6. In particular the proposed derivation of (DESC-univ) needs
neither §5 nor an all-map descent premise. It asserts no fullness on
lax cells of a localisation. It does not settle the general hom
formula for arbitrary cosieve pushouts.
