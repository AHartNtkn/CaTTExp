# Base-fixing decorations — the quantifier on comparisons

The question specifies a comparison for each substitution between pastings.
With that quantifier **general Q1 is false**, even with the identity at each
pasting and even testing whole substitutions, with all their entries at once.
The obstruction is sharing a face across two terms that can become parallel
at a nonpasting substitution. Sections 1–4 give the counterexample. Section 5
proves the positive result if the intended hypothesis was a homotopy coherent
natural equivalence. The companion analysis proves the two named instances
directly, without having to assume any coherent choice of the given
pasting equivalences.

## 1. Two systems

Use the three slots of an interval, in order of its two vertices and edge.
Here we use exactly the freedom in §1 of the question to specify the types
$T_{m,l}$. There is no requirement there that they be Leibniz types, be
linear, or have dimension $m+1+|l|$. If one requires the canonical cocone
tables and head maps, the positive argument applies instead.

Use the first slot of an object $x$ for a leg $q_x:x\to X$. In the
native weak hom $(x,X)$ a scalar is a 2-cell on the identity of $q_x$
(global dimension 3). Write $A\otimes C$ for vertical composition of
scalars, $u\otimes 1$ and $1\otimes u$ for its two whiskerings on
morphisms between scalars, and write $uv$ in execution order. Use fixed
binary native heads. The following entries are free variables.

| Input | Slot | Entry |
|---|---|---|
| $f:x\to y$ | first vertex | scalar $A_f$ |
| $f$ | edge | $B_f:A_f\to A_f$ |
| $a:f\Rightarrow f'$ | first vertex | $P_a:A_f\to A_f$ |
| $b:a\to a'$ | first vertex | $T_b:P_a P_{a'}\to P_a P_{a'}$ |

Here $a,a'$ are parallel. All other slots, including all slots above
input dimension three, are independent legs from the initial vertex to
$X$. At an object use that object itself. Their value on a head is the
distinguished leg there. The second vertex slot can always be taken
before the edge. This specifies disk types with exactly the allowed
dependences, including $B_f$ on a proper parameter face. All apparent
products use the same written heads at both ends.

Fix three raw heads
$$
 M(f,g):x\to z,\quad
 h(a,g):M(f,g)\Rightarrow M(f',g),\quad
 k(f,g):M(f,g)\Rightarrow M(f,g)
$$
on the binary path, the right whiskering arity, and the binary path,
respectively. Use the ordinary operation heads for the first two and the
full coherence on the path for the third. In particular $k$ is a
head in its own arity. Its first input $f$ is available in the generic
term. Pattern matching below is on the head label alone.

* On $M(f,g)$ put $A=A_f\otimes A_f$. On every other 1-head put
  $A=1_{1_{q_x}}$. On every 1-head put $B=1_A$.
* For $h(a,g)$ the **same** system puts $P=P_a\otimes 1_{A_f}$
  and the **split** system puts $P=1_{A_f}\otimes P_a$.
  For $k(f,g)$ both put $P=B_f\otimes 1_{A_f}$.
  On every other 2-head use the identity of the decorated source scalar.
* On every 3-head use the identity on the required product of the two
  decorated faces. Use the leg rule for the remaining entries.

These are typed instructions for generic terms, including those with
complicated boundary expressions. In the last two default clauses one
first decorates those expressions in the generic context. All applications
then substitute the input data. This proves face compatibility by recursion,
also at repeated arguments. On a pasting all variable faces are variables,
so the presentations are literally identical. Choose both directions to
be the identity.

## 2. Every substitution between pastings passes

We give the needed raw comparison calculus. In one native hom take
scalars as objects, and arrows between them modulo invertible cells one
level higher. This is a category with bifunctor $\otimes$ and natural
isomorphisms $c_{A,C}:A\otimes C\to C\otimes A$.

Here are details of the weak Eckmann–Hilton argument needed for that
assertion. Associativity, units and functoriality of the two whiskerings
hold in this category by native pasting coherence. The two orders of
acting on separate inputs agree by exchange in the generic pair of
composable higher globes. Use the other composition, along the object,
to place $A,C$ side by side at the composite of two identity 1-cells.
Transport that composite to the identity with a unitor and its inverse.
The two serializations first act on the left then right, or first right
then left. After transport the separate actions identify with $A,C$ by
right and left unitor naturality, using the comparison of the two unitors
at the identity. Insert the inverse-unitor cancellation between successive
actions. The exchange between the serializations therefore gives $c$.
Every step is invertible. For naturality in an arbitrary arrow replace
the moving scalar in each elementary step by a globe one dimension higher.
For unitor naturality use the single moving globe with the stationary
identity inserted by the term, for exchange use the two adjacent globes
with the extra cell in one of them. The two routes have identical strict
pastes in these ordinary globular arities, so native FULL supplies the
invertible next cell before specialization. The comparison of unitors
and cancellations are constant steps, whose whiskerings commute with
the moving arrow by exchange. Pasting proves naturality in either
variable. This proof requires neither involutivity of $c$ nor any
coherence theorem on the scalar context itself.

Fix a substitution from the variables of a pasting $R$ to terms over a
pasting $Q$. Consider one edge of $R$ with image $u$. In a pasting,
all 2-variables with this edge as source have the same target edge
(the next vertex in the corresponding desuspended string). Distinct
edges of $R$ can have the same image without being the same variable.
For the image $u'$ of that next edge we seek **one** isomorphism $e$
of $A_u$ intertwining the same and split values of every $P_w$ for
$w:u\Rightarrow u'$, and also intertwining $B_u$. With no outgoing
2-variable only the latter condition matters.

Proceed recursively on $u$.

1. If $u$ is a variable, take the identity. No special head has that
   source, so all $P$ values coincide. If $u$ is a head other than
   $M$, again take the identity. There are no 2-variables in $Q$ at
   a composite source.
2. Suppose $u=M(f,g)$. If $u'$ is not literally $M(f',g)$, neither
   special head applies. Take the identity. If $f$ is a variable and
   $f'=f$, also take the identity. Indeed a 2-term $a:f\Rightarrow f$
   over the pasting $Q$ cannot be a variable, and neither special head
   can have source $f$. Thus $P_a$ is an identity, both whiskerings
   represent identities, and the $k$ value is common.
3. Otherwise take $e$ to act by the recursively obtained comparison
   for $(f,f')$ on the first copy, followed by the swap $c_{A_f,A_f}$.
   Functoriality and naturality intertwine all $h$ values. If $k$
   applies here, $f$ is composite, so $B_f$ is an identity. All other
   heads give identity arrows. In every composite case $B_u$ itself
   is an identity. This proves the simultaneous assertion.

For precision, these commuting squares in the category of scalars give
invertible **context** comparisons. Keep fixed the common base, legs,
and the blocks at edges sent to variables, where both assignments agree
on all dependent $P$ entries. At an edge sent to a composite use the
isomorphism above between the two scalar values. For each endomorphism
entry $p$ use an invertible higher cell witnessing the square
$p_0 e\Rightarrow e p_1$. Equality in the category used above provides
such a cell since invertible cells compose and reverse.

One can see the relative homotopy directly. Use a cylinder presentation
with two copies of each moving scalar, an invertible edge between them,
two copies of each endomorphism and its invertible square, with complete
forests. Each endpoint inclusion is trivial. The scalar step is the
elementary horn in the companion analysis. For the square step, lifting
against a homwise equifibration with one endomorphism fixed is precisely
the relative endpoint lifting for a reversible 1-cylinder in the shifted
native hom. The two pads are composition with the prescribed equivalence
on either side. See the mixed-cells report round 5, Appendix B4,
Theorem 2.1 and the opposite endpoint version (reverse the top direction
and exchange left and right paddings). This lifts the other endomorphism
and the actual square, then the package lifting in §1 of the companion
analysis lifts its forest. Equivalently apply the two-sided invertible
whiskering argument of B4 in this single hom. The fold to the original
presentation takes the scalar edge to identity and the squares to
unitors, so this is a cylinder under the fixed part. A 3-variable sent
to a variable has only variable faces and lies in the fixed part.
For each remaining $T$ both assignments factor through the same
substitution on the domain sending that generator to the written
identity on its product. Precompose the homotopy by that substitution.
All higher slots are independent legs. This proves the claim for the
entire diagram, in both directions, under the base substitution.

## 3. A finite base that separates them

Take three vertices, $f:x\to y$, $g:y\to z$, and
$$
               a:f\Rightarrow f,\qquad b:h(a,g)\to k(f,g).
$$
In addition to the legs there are $A_f,A_g$, three endomorphisms
$B_f,B_g,P_a$ and one 5-cell $T_b$. Write $A=A_f$, $P=P_a$, $B=B_f$.
Its two possible loop bases are
$$
          (P\otimes 1)(B\otimes 1),\qquad
          (1\otimes P)(B\otimes 1).                         \tag{2}
$$
Each product acts on $A\otimes A$. The loop $a$ makes the exceptional
case of step 2 impossible to handle by the same argument. To exclude
**any** equivalence, including unrelated choices on the generators,
we use two models.

### Counts forced by any equivalence

Use a two-pole suspension, sending the three old objects to the first
pole and the apex to the second. Equivalently pull it back to the fixed
object set with those labels. Inactive homs are terminal, reverse homs
empty. The active hom has one object, one 1-cell, natural numbers as
2-cells, a copy of the additive monoid of natural numbers as endomorphisms
of each 2-cell, and again natural numbers as endomorphisms of each
3-cell. Higher cells are identities. Composition adds in each active
coordinate, carrying along the fixed lower boundary. This is a strict
gaunt target.

Assignments extending the fixed base are exactly independent choices
of two strand counts, three dot counts and one loop count. Both (2)
allow every such choice. On this target homotopic assignments are equal.
Precomposition by a substitution gives a nonnegative integral linear
map in each of the three degrees separately. Indeed under the collapse
all heads read ordinary strict pastes in the active hom, so the top
count is the sum of the counts of the top occurrences. Inactive inputs
and identities contribute zero. Thus inverse-up-to-homotopy substitutions
would give mutually inverse matrices over the naturals. They permute
the indecomposable vectors. In particular they preserve the assignment
of **one in every coordinate**.

### A model retaining incidence

Use the following ordinary weak hom. At its bottom it has one object
and one 1-cell. Its 2-cells are natural numbers of strands. A 3-cell
on $j$ strands is a permutation with a nonnegative dot count on each
input strand. Compose by following the strands and adding counts.
Tensor is ordered juxtaposition with block permutations as symmetries.
Only 4-endomorphisms are allowed. Their values are natural numbers,
with positive values permitted exactly when **some strand carries
at least two dots**. All their compositions add and higher cells are
identities. The test survives tensoring and composition on either side
since neither operation splits a strand. This defines a strict symmetric
monoidal 2-category at the indicated shift. Totals give a map to the
preceding strict hom.

For clarity, here is a direct CaTT action verifying that this model
works even for arbitrary heads. In an ordinary pasting arity decompose
each desuspended factor again into a string of suspensions. Each
successive position in those inner strings is a slot for parallel
2-generators. The 2-generators at a slot are the vertices of its next
pasting, the 3-generators are its edges, and so on.

* A strict 2-paste traverses a consecutive interval of columns and
  in each column a consecutive interval of slots. It selects one
  2-generator per occupied slot. For a raw 2-term keep the order of
  its blocks by concatenating them in the chosen order of each
  operation (use column order then slot order at a generic head).
  Identities give empty blocks. The slot labels are retained even
  when their assigned values coincide.
* A strict 3-paste has the same slots at both ends with a path of
  3-generators at each. Between the actual orders of the two 2-terms
  route each block to its matching slot and apply that path's composite
  within it. This gives a dotted permutation. A strict 4-paste compares
  those paths slotwise. Each 4-generator has equal underlying dotted
  permutations at its ends, so the routings agree. Add its 4-counts.
  If positive, a contributing path contains a two-dot strand, which
  persists in the result. A 5-paste preserves that sum by the identity
  condition on its generating 5-cells. All further actions are forced.
* Apply these prescriptions at a head to its ordinary strict cell and
  its actual evaluated faces. To verify the preceding face rules
  inductively under substitution into another pasting, each slot
  expands to the interval family of its substituted 2-cell. Parallel
  substitutions expand to the same slot family, since the intervening
  3-paste has matching slots. Distinct occupied slots expand disjointly
  by concatenation of intervals, allowing empty intervals. Routing by
  an outer slot and then its inner slot is routing by the expanded
  slot. On successive paths the middle routings cancel, leaving just
  the composite path in each expanded slot. Counts add over the same
  expansion. These statements also follow by writing the free ordinary
  strict hom as the cartesian product of its consecutive desuspended
  factors twice. They prove the face rules for every raw expression
  on a pasting by induction. For a general assignment the head acts
  on its generic slots before forgetting names. The raw substitution
  law then follows by evaluation of the term tree. In particular
  the native binary operations used in (2) are ordinary juxtaposition
  and composition, with the written block orders.

To use this hom in L, apply [R2] Part VI §§3–6. In a two-colouring
of a crossing arity there is a single active slice. Evaluate the lower
boundaries generically there and use ordinary pasting FULL to lift the
projected strict cell between them, once per head and active index.
Keep literal suspensions on native heads. This construction is natural
in strict maps of ordinary algebras, hence also in the totals map.
It yields the strict interpretation above on the count target.

In the same system send each scalar generator to one strand and every
dot generator to one dot. The first product in (2) has profile $(2,0)$,
so send $T_b$ to count one. If the two contexts were equivalent, pull
this assignment back along the substitution from split to same. By the
totals argument every count must still be one. A single strand has
only its identity permutation, so the other product in (2) necessarily
has profile $(1,1)$. Its 4-endomorphism in the hom must have count zero.
This contradiction excludes the equivalence under the base.

## 4. What fails to compose

The comparison for $h$ can use a swap at the doubled scalar, while the
one for $k$ can keep its first strand fixed. Over a pasting the simultaneous
case with first input a variable and equal endpoints has trivial $P_a$.
The new base gives that same input a free $P_a$. Thus even existence
of comparisons for every entire pasting substitution does not guarantee
a single compatible comparison on shared boundaries. This is why Q2
cannot imply unrestricted pointwise Q1.

## 5. If compatibility means a coherent natural equivalence

Here is a precise alternative quantifier and its proof. Regard a
decoration as a functor on the category of free L pastings **with all
term substitutions**, in free-algebra direction. Retain the natural map
from the undecorated functor with the isolated apex. Assume an equivalence
of these diagrams in the localized functor category under that map,
i.e. including the homotopies for strings of substitutions. Then the
answer for every finite computad is **yes**.

We give details because a density argument using just the generating
globes of the base would miss their composite attaching maps. Work over
a fixed set of colours for the old vertices, with the isolated apex.
A coloured shape is freely reindexed to those objects. Reindexing is
left Quillen, since restriction selects the specified homs and preserves
fibrations and trivial fibrations. Thus the assumption applies also to
coloured shapes by derived reindexing, coherently along the vertex maps.
The following argument works in the localization, using homotopy colimits
of cofibrant presentations. Write $F$ for free raw L on a globular set,
$U$ for underlying globular set and $T=UF$. Write $D$ for either
decoration, and also use the same argument for the undecorated arrow
source. Extend the syntax to small diagrams by unions. Every expression
uses only finite data.

### Free on a globular set

On $FZ$, the homotopy left Kan extension of the pasting diagram has
value $D(FZ)$. Indeed among maps from free pastings to $FZ$ the
subcategory of globular labellings, with globular maps, is final for
homotopy colimits. For any term map $FP\to FZ$ the category of its
factorizations through such a labelling has an initial object. Expand
the terms of $P$ at their generic ordinary strict arities, identifying
their matching faces. This is one pasting shape, with its map to $Z$.

More explicitly, the globular labellings of a pasting $P$ in $TZ$
are a disjoint union of representables in $Z$ indexed by labellings
in $T1$. Each cell of $T1$ specifies an ordinary globular pasting
arity. Its source and target arities are its globular faces, allowing
identity repetitions. This is the cartesian arity calculation of the
mixed-cells report round 3, Part II §6.1, restricted to variables and
raw heads. The lifting there retains every head, so the restriction
holds for L. Gluing these arities in the pattern $P$ gives the ordinary
strict substitution arity (including identity collapses). A
factorization is uniquely a relabelling of that generic one. Colours
are pulled back from the final labelling. This proves the asserted
initiality.

For globular maps alone the extension from globes to pastings and then
to globular sets is computed by gluing the generator disks. In fact
the category of labelled globes is the category of elements, direct by
dimension. The latching object for a disk is the decoration of its
boundary, and its inclusion is cellular. Thus ordinary gluing computes
derived gluing, including when two faces receive the same label.
This proves the claim by composition of left Kan extensions. The
comparison is the canonical cone of substitutions, hence natural
also for **term** maps between the free objects.

### Passing to actual attaching terms

For $A=A_\Gamma$ use the augmented simplicial free resolution with
degree $k$ equal to $F T^k UA$. Its faces evaluate the outer layer,
multiply adjacent layers and finally evaluate in $A$. Degeneracies
insert variable layers. Decoration applies to this diagram and to
the augmentation by the head substitution law. We claim that
$$
                 |D(F T^\bullet UA)|\longrightarrow D(A)
                                                        \tag{3}
$$
is an equivalence. No preservation of arbitrary realizations by $U$
is needed.

Here is a cell proof of (3). The degree-$k$ generator labels are
$z\in T^k UA$ with flattening $t\in UA$. Each carries a whole decorated
disk relative to its decorated boundary. Order blocks first by input
dimension and then by size of the flattened raw term within that
dimension, variables first. Include all simplicial degrees of a block
at once. Variables in an attaching term of a lower dimension have
already entered, whatever their size. No input to a raw head exceeds
its output dimension. For a nonvariable outer head the outer face
$d_0$ uses only the blocks of its actual arguments and their faces,
hence earlier blocks. All other faces just relabel a disk, preserving
the flattening. A variable outer layer is a degeneracy and its $d_0$
just removes that layer. The face structure therefore preserves this
filtration.

For a variable $t$ the only labels over it are repeated variable layers
since syntax is free. Its step after realization is one attachment along
the realized boundary. For a nonvariable $t$ the following explicitly
computes its step. In degree $k$ take the set of labels over $t$, with
a disjoint basepoint for the previous stage. For $k>0$ let $d_0$ send
a nonvariable outer layer to that point and strip a variable outer
layer. Use the ordinary other faces and degeneracies. This pointed
simplicial set has contractible realization. To see it, consider only
labels with nonvariable outer layer in positive degrees, retaining
$d_1,\ldots,d_k$ and $s_1,\ldots,s_k$, augmented in degree zero by
$t$. With degrees shifted down one this is a split augmented simplicial
set. Its extra initial degeneracy takes $h[\delta]$ to the same outer
head applied to the variable lift of each argument in the next layer.
At $t$ itself lift the actual arguments of its root. This is typed
because the variable unit is globular. The first retained face undoes
the lift, the others commute past it by evaluation on the arguments,
and doubling the lift inserts a variable layer. These are the extra
degeneracy identities. Thus this shifted set realizes to a contractible
space over the single $t$. In the original pointed set every remaining
positive simplex is an iterated $s_0$ of a retained one or of $t$, apart
from the basepoint. Its realization is the unreduced suspension of the
shifted realization, with ends the basepoint and $t$ (cone off the
$d_0$ face and use the augmentation at the other vertex). This proves
the assertion.

To check that this index computation really gives a trivial attachment,
write $K\hookrightarrow J$ for the decorated boundary and disk of this
block. In realization by simplicial skeleta a nondegenerate label of
degree $k$ attaches $J$ tensored with $\Delta^k$ along its simplicial
boundary and $K$ tensored with that simplex. This follows from the
cellular disk gluing degreewise, since the degeneracies include exactly
the variable-layer subdiagrams. For the nonvariable block group the
simplices into pairs as follows. Pair $t$ with its extra lift. Pair each
nondegenerate retained simplex outside the image of the extra lift with
its extra lift. In ordinary degrees the paired lower face is $d_1$.
The upper simplex has the shallow outer head and all its immediate
arguments variable in the next layer. This characterizes that image
by applying $d_1$. A lift of an image is degenerate, and a lift of a
nonimage nondegenerate simplex is nondegenerate by the face identities
(or by inspecting variable layers). Attach pairs in increasing lower
dimension. The $d_0$ face of the upper simplex lands in earlier term
blocks. Every face beyond $d_1$ is a lift of a lower face, hence already
present, as is the boundary of the paired lower simplex. Thus each step
is the pushout product of $K\to J$ with a simplicial horn inclusion,
computed with space tensors in the localization. It is an equivalence
since a horn and a simplex are both contractible. This argument allows
arbitrary actual attaching maps on $d_0$. It explains why simply
counting the labels without controlling that face would not suffice.

Compare this filtration with $D(A)$ filtered by its declared generators,
stationary at the nonvariable steps. At variable steps the augmentation
is the identity on the attaching disk and boundary, and evaluates their
faces to the actual attaching expressions. Gluing and passage to the
union prove (3). Applying the whole construction also to the base
inclusion gives (3) as a comparison of arrows. The coherent equivalence
on pastings therefore gives an equivalence of the two targets under
$A_\Gamma$ and the apex. These relative free algebras are cofibrant
and fibrant in the undercategory, so the equivalence has strict map
representatives and relative homotopy inverses as required.

The arity reference for this section is
<https://github.com/AHartNtkn/CaTTExp/blob/5e2182671e64c89881b485a6437933e5b7fd9238/notes/conjectures/answered/gray-catt-invertible-mixed-cells-r3-2026-12-14.md>.
