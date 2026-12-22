# Base-fixing equivalence of Gray cocone decorations

**Q1 has two different answers.** For (I) and (II) the equivalence holds for
every finite base and every $n$. This includes Q3, with no condition on the
failing hom. For arbitrary systems, existence of an invertible comparison for
each pasting substitution, as in §1 of the question, is insufficient. The
companion *Base-fixing decorations — the quantifier on comparisons* gives a
counterexample and identifies the stronger, coherent version that does work.

**Q2.** Both the marked collapse in (a) and the Morita argument in (b)
work for the cocone presentations. The key test is a disk with **two
independent copies of its last atom**. One compares the attaching sphere of
the prism there, before making the prism invertible. This avoids transporting
backwards along any directed cell. The proof uses the fixed-object left
semimodel structure and the homwise strong Steiner theorem granted in the
question. It is a mathematical proof, with finite checks described at the end.

## 1. Conventions and the elementary horn

Write maps in the direction of free algebras, so a map assigns terms to
generators of its domain. Include the isolated apex in the fixed base $B$.
Treat an invertibility mark on a positive hom cell as a free complete
witness. Take separate left and right inverses and the two cancellation
cells, then repeat on the cancellations, with no equations. All new cells
in these forests live in native homs. A map out assigns actual witnesses.
This is a cofibrant presentation of the marking. All the arguments below
are about the free L extension, so arbitrary L heads may use these fields.

Use $D_r$ for the free globe at a specified hom in **hom dimension** $r$,
and $E_{r+1}$ for $D_{r+1}$ with that forest on its top. All pushouts
will be in fixed-object L-algebras. Both maps
$$
                   D_r \longrightarrow E_{r+1}
$$
selecting one side are trivial cofibrations. In a lifting square against
a homwise equifibration, first lift the equivalence with one end prescribed
(including the target-end variant). This supplies its other end with
exactly the given image. Then lift the prescribed inverse and cancellation
data, level by level in the forest. These are Fujii–Hoshino–Maehara,
[Propositions 4.1.2 and 4.4.2](https://arxiv.org/pdf/2511.09849),
applied in a native hom. Freeness gives the L-map. The lifting property
and cofibrant source give the claim. In particular this works for $r=0$.
For the L transfer and complete forests see the mixed-cells report,
round 5, Appendix E5 §§1–4. The first lift is essential since a general
forward cell has no given inverse.

Here and below a pushout of such a map at a cofibrant object is again
trivial by lifting. This remains true on substituting a disk in a context
with other objects, even when vertices coincide. In a lifting problem pull
both algebras back along the specified function on vertices, using their
homs at the selected pairs. Head actions restrict and the fibration
condition persists. A lift there is exactly the required assignment of
the new fields here.

We use three other elementary facts in this structure.

* **Gluing.** For cofibrant $U,V,W$ the pushout of $V\leftarrow U\to W$
  with $U\to W$ a cofibration computes the homotopy pushout. Equivalently
  one may replace the other leg by a cofibration followed by a trivial
  fibration and use the cube lemma for cofibrant objects. We use the same
  argument for diagrams under a fixed cofibrant base, all legs out of
  that base cofibrations when computing relative colimits. For comparison
  with a strict, possibly noncofibrant object one uses **derived** colimits
  on that side. A weak equivalence of spans induces an equivalence of
  those colimits, respecting both structural maps.
* **Rigid target.** A weak equivalence to a strict model with no nonidentity
  equivalences in its homs is a globular trivial fibration. Essential
  surjectivity at each prescribed boundary is then literal surjectivity.
  Thus FULL and ELid apply also to a cofibrant marked presentation once
  its map to such a target is weak. All strict targets below have strong
  Steiner homs, hence this rigidity (also [R2] Parts II–III).
* **A marked pushout.** Inverting a specified family of positive hom cells
  amounts to pushing out the coproduct of $D_k\to E_k$ over the maps
  classifying them. This is a homotopy pushout at a cofibrant source.
  Consequently two weakly equivalent presentations over the same strict
  target, carrying those globes to the very same cells there, have
  equivalent marked pushouts over the target with the specified images
  inverted. To compare to a further collapse, give the two diagrams the
  same cocone to that collapse (all inverse fields on an identity are
  identities). This argument needs no equivalence from the directed
  interval to a point.

## 2. The last pair on a disk

Take the base globe of a variable $v$ of dimension $m$ and just the
parameter face globe of $l$, $|l|=d$. The two endpoint presentations may
use different literal attaching terms. Identify their strict models by the
labelled atomic tables of the question, including the parameter reindexing
in (I). Put $r=m+d$. The two top cells $a,b$ have hom dimension $r$.
The comparison $k$ has hom dimension $r+1$. Its two faces are the
Leibniz pastes, with both base and parameter boundary prisms.

We claim that **from the prefix containing either one of $a,b$ and all
the lower marked pairs**, adjoining the other top and $k$ with its forest
is a trivial cofibration. Induct on $r$. Templates for proper faces use
the same choices on intersections. Consequently, from either one-ended
disk prefix one can adjoin all the opposite lower cells and their marked
prisms by pushouts of the earlier claims, in face order. Use the proper
base faces with all parameter cells and the top with proper parameter faces.
This works with or without the chosen top already present. At $r=0$ there
are no such steps.

Let $L$ be the two-ended lower prefix with the lower forests, and $L_i$
its single-ended versions. Let $U$ be the strict single-ended lower prefix.
Then $L_i\to L$ is trivial and $L\to U$ is weak by two-out-of-three.
Here collapse means tensoring the last interval with its augmentation,
sending both endpoint copies to the corresponding atom and each comparison
to an identity. The maps on forests are forced. The homwise strong Steiner
test applies to $L_i$ and also to $L_i$ with its top present. In fact in
the disk the missing atom is at the first vertex and the sink, so there
are no further words containing it. The remaining hom bases are closed
under faces. This also describes the vertex case, including the empty
leg hom before its first attachment.

### The two-top calculation

Let $V=L[a,b]$, with no top prism yet. Write $S$ for $U$ with two
independent copies of the top atom with identical attaching tables.
The canonical map
$$
                             V\longrightarrow S
$$
is weak. Here are details to justify the assertion for different raw types.

Choose the first lower presentation $L_1$. Its map to $U$ is globular
trivial. Lift $L\to U$ to $L_1$ relative to $L_1$ itself. This gives a
weak retraction $p$. Attach both tops to $L_1$ along the two attaching
maps sent through $p$. The induced map from $V$ is weak by gluing the
two globe boundaries. In the new ordinary presentation the two attaching
maps have identical strict tables. Duplicating the last basis element
preserves unitality and strong loop-freeness. The two elements have the
same incidences with earlier elements and none with one another, so put
them next to one another in an incidence order. The enriched presentation
adds no other words by the first-vertex-to-sink observation. Thus the
homwise strong Steiner theorem applies with target $S$, proving the
assertion. In particular one can also take the ordinary presentation
$V_0=L_1[a,b_0]$ with the **same written type** twice and get a weak
map to $S$.

After collapse of the lower prisms the two faces of $k$ in $S$ are
precisely $a,b$ in one order. Indeed the top boundary row of the tensor
atom has one endpoint term on each side, of coefficient one. Every
other summand contains the interval edge and projects to zero. Thus the
projected top rows are the singletons $a,b$. The parallel tables below
them are their atomic faces. More explicitly, each projected
lower row must contain the appropriate positive or negative part of the
differential of the row above. Inducting gives containment of the whole
atom. Equality follows from unitality in row zero and then upwards,
since any surplus common positive chain at the first differing level
would have zero differential, impossible in positive degree by strong
loop-freeness. Indeed a least generator in its support has a negative
face by unitality. Cancellation would require that face to be positive
for a still earlier generator in the support. This checks the full
faces, including possible whiskers. In degree zero use augmentation one
directly. The sign decides only which end is first.

Now compare the spans
$$
 V\ \longleftarrow\ \partial D_{r+1}\ \longrightarrow\ E_{r+1},
 \qquad
 V_0\ \longleftarrow\ \partial D_{r+1}\ \longrightarrow\ E_{r+1}.
$$
Use the actual prism sphere on the left and the literal parallel pair on
the right. They map by objectwise weak equivalences to the same span
with $S$ in the first position. Both ordinary pushouts therefore compute
equivalent homotopy pushouts. The second is the elementary horn of §1
over $L_1[a]$. Its collapse to the ordinary one-top strict model is weak
by two-out-of-three. The comparison of spans is over that collapse, so
the first pushout has weak collapse as well. Each one-top prefix $L[a]$
or $L[b]$ already maps weakly to that model by the lower induction.
The two inclusions into the first pushout are consequently weak and
cellular. This proves the claim on both sides and closes the induction.

The argument uses a free face in the homotopical sense verified here.
A symbol occurring once inside an arbitrary noninvertible whisker would
not justify the elementary horn argument.

## 3. The generic heads, including many intervals

For clarity we give the extension of [R3] §7 to every head. This also
specifies the common strict choices used in (I) and (II). We use the
L presentations in the question, with generic lifts of the indicated
Gray cells. A strict quotient alone would not specify those lifts.

Write a pasting arity as a string of suspensions, with hom complexes
$T_i$ between consecutive vertices. Use the notation of [R1] Part III,
$$
 H_s=\mathbb Z[0],\qquad
 H_i=C(T_{i+1})\amalg_{T_{i+1}}(T_{i+1}\otimes H_{i+1}).
$$
The leg is $q_i$. In $C(T)$ one has
$dq_t=q_{dt}+(-1)^{|t|}t-\epsilon(t)q$, with the ordinary differential
zero on degree zero and augmentation extended by zero. The hom to the
apex is $H_i\otimes D$ with $D=(\lambda D^n)^\circ$. For comparisons
use $D\otimes(\lambda D^1)^\circ$. These are exactly the labelled
tables of the two presentations. Under transposition the last factor
records the parameter cell. Under odd duality reverse the order of the
global tensor and join factors, identifying the dual globe by swapping
the appropriate poles. The shift to hom dimensions negates the parameter
differential. Fix that identification once throughout.

For a string $t_1\otimes\cdots\otimes t_j$ starting at the current
vertex, extend the crossing hom to the cone by sending the initial leg
to the initial leg, the undecorated tensor to the tensor followed by the
terminal leg, and its cone generator to
$$
 \sum_{i=1}^j t_1\otimes\cdots\otimes t_{i-1}\otimes q_{t_i}
                       \prod_{h>i}\epsilon(t_h).                  \tag{1}
$$
For the empty string the two legs coincide and the cone generator goes
to zero. This is a positive augmented chain map. For two blocks it is
$t\otimes q_u+\epsilon(u)q_t$. In the differential the seam terms
$-(-1)^{|t|}\epsilon(u)t\otimes q_{\rm seam}$ and its opposite cancel,
and $\epsilon d=0$. The remaining terms give exactly the displayed
cone differential. Iteration yields (1) since augmentation multiplies.
This proves associativity under every subdivision, including empty
blocks. It is natural separately in positive augmented maps on blocks.

A strict term on an interval classifies a globe map into the crossing
hom. Apply $C$ to its chain map, follow by (1), and tensor by the
parameter identity. More generally a substitution between pastings maps
vertices monotonically and each consecutive hom to its corresponding
block, possibly the unit. On arbitrary words its strict map is the
tensor of those maps followed by composition. The preceding subdivision
and naturality equations therefore give the same extended map for a
composite substitution as for the two successive extensions. This
uses the Steiner identification on the crossing homs and includes mixed
atoms before any cartesian projection. In particular the strict disk
map restricts on every face to the map for the actual written face
expression. Projection of the comparison interval commutes with all
of these formulas.

For a disk choose the types in order of base dimension and then parameter
dimension, working in the face globe of the parameter cell. Lift the two
strict faces over common literal poles by FULL on the prefix, starting
at the bottom. The same argument realizes the unmarked Leibniz types
with the extra interval, with the given endpoint types. In that disk
the only missing word at the last step is again the top atom. On a
pasting base glue by its variable faces. This gives the coherent unmarked
generic contexts of §2 items 1–2 of the question.

First apply the disk pair claim to such a pasting base. From one endpoint
adjoin the opposite entries and the marked prisms in face order. Every
step is the pushout of the disk inclusion just proved, since the
attaching faces are variable faces. Hence the entire inclusion is trivial.
Composing with collapse gives the endpoint unit. It follows that
$$
             G(Q)^{\rm inv}\longrightarrow \mathfrak F(\mathcal C_2(Q))
$$
is weak, hence globular trivial. **This is Q2(a)** in all dimensions.
Even if one chooses other unmarked realizations with the same atomic
tables and coherent unmarked model, §1's marked pushout comparison over
the common unmarked strict model gives the same conclusion.

For each generic head use the given endpoint terms. In the marked
comparison context fill its comparison entries in increasing parameter
dimension, with the images of the lower base faces already assigned
by recursion on the head's boundary expressions. The required type is
the disk prism type under these assignments. It is literally well
formed by substitution. Its collapsed faces are the cell of (1) on
both sides by the disk calculation and functoriality. Lift the identity
by FULL. Lift a complete forest by the same FULL, one field at a time
over identities. Endpoint terms themselves can be chosen by exactly
this induction in the single-ended contexts using (1) as the prescribed
cell. The inductions are well founded on output dimension for generic
boundary terms, on the parameter face order within a term, and on
proper argument trees for applications. Use the same choices on common
faces. No simultaneous lifting of unrelated terms with equal strict
images in the actual base is involved.

## 4. Descent to the actual base and Morita transport

For a term $w$ let its combined data be the two decorations, the prism
entries and their forests. For a variable read these from its declarations.
For a head application substitute all input data into the fixed generic
terms of §3. On each field this commutes with further decorated substitution
by literal associativity. In particular the two projections give the
original endpoint terms, even for a composite used repeatedly.

Construct $M(\Gamma)$ by adjoining the pairs with these attaching maps
in declaration order and parameter face order. From either endpoint
one may keep all its entries in place and adjoin the other side and the
forests in that order. At each step the map from the one-top disk prefix
sends the base globe to the actual variable, lower faces to the combined
data of their expressions and the existing top to its endpoint variable.
Its type checks by the preceding substitution identity. Pushing out the
disk inclusion now gives precisely the other variable and its marked
comparison, with no relations on earlier entries. Thus both inclusions
$$
              A_1\xrightarrow{i_1} M(\Gamma)
                       \xleftarrow{i_2} A_2
$$
are trivial cofibrations under $B$. This proof only used the strict
collapse on pastings. For example the hom $(x,z)$ of [R3] stays fixed
at every step, for $n=0,1$ and for higher $n$ alike.

Here is the Morita lemma of Q2(b) explicitly. The same conclusion holds
for a span built by any succession of elementary invertible horns of
§1, or the transported horns proved trivial in §2. Lifting against the
terminal fibrations gives strict retractions $r_i$ under $B$. Take
$\sigma=r_2i_1$ and $\tau=r_1i_2$. They assign raw terms because the
targets are the two ordinary free algebras. To get the comparison on
$A_1$, compare $r_1 i_2 r_2$ and $r_1$ on $M$ relative to $A_2$.
They agree there. Factor the diagonal of $A_1$ by a path object and
lift against its endpoint fibration along $i_2$, using the constant
path on $A_2$. Restrict along $i_1$. This gives $\tau\sigma\simeq 1$
relative to $B$. Exchange indices for the other comparison. Equivalently
use the relative cylinder of free declarations under $B$, with the base
held stationary. This is the undercategory formulation of §1 of the
question. No strict diagonal into a particular nonreflexive raw
cylinder algebra is required.

In any parameter fibre, restricting derived maps out of the span into a
fibrant model gives natural equivalences of the corresponding spaces of
structures, inverse to extension up to contractible choice. The same
substitutions and homotopies act by reindexing in any carrier, so the
equivalence is natural in the carrier. More explicitly, a strong map
of structures over a carrier arrow is an invertible comparison of the
pushed-forward first structure with the second. This is a path space
in the second fibre. The natural equivalence identifies these spaces
over every arrow, compatibly with composition by naturality, and it is
essentially surjective on each fibre. Thus it identifies the categories
of models with strong maps over the carriers. It carries an initial
model to an initial model since all its outgoing mapping spaces stay
contractible. In particular $\mu\Delta_1\simeq\mu\Delta_2$ whenever
the initial models exist.
For contravariant representations, apply the equivalence to the two
functors of test objects. Evaluate at the respective universal elements
to obtain maps of representatives. Naturality identifies both composites
with the maps classified by the original universal elements, hence with
identities. This also works on represented higher levels by using the
same natural equivalence on the parameter diagrams. The argument
transports existing universal properties and assumes no existence theorem
for arbitrary representatives.

## 5. Scope and checks

The proof uses the two L decoration systems specified in the question.
It does not assert that an independently chosen tensor presentation on
an arbitrary base comes with a syntactic projection. The weak pointwise
hypothesis for general systems does not provide the marked head lifts
of §3, as the companion counterexample shows.

Run the accompanying files with Python 3.10+ and the native L checker.

~~~sh
python3 -I gray-catt-base-fixing-decorations-check-2026-12-22.py
kcheck gray-catt-base-fixing-decorations-2026-12-22.ktt
~~~

The Python calculation compares the differential on both sides of
(1) for 5,461 strings, checks 36,409 cuts including empty blocks,
computes both hemispheres of 81 prisms and tests the strand model
on 26,578 pairs of arrows. The kernel input checks the actual types
in (2) of the companion and the first reverse transport, with negative
controls for both. All 20 items passed. These finite checks complement
the all-dimensional arguments. [R1]–[R3] refer to the reports pinned in
the question. The additional L semimodel reference is
<https://github.com/AHartNtkn/CaTTExp/blob/5e2182671e64c89881b485a6437933e5b7fd9238/notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md>.

# Verification (2026-12-22, thread "Take over orphaned invertibility and colimit items") [pass at argument level; finite checks reproduce]

The verifier did not write the response. The verifier did write the prompt, and an in-house sketch with an overlapping route (`notes/unified-engine.md` §5.3, "Base-fixing equivalence by cylinder lifting"). That sketch is under an independent check in the thread "Verify coherence for homwise Steiner diagrams", which has been told about this response. A further independent check of the response by that thread is welcome.

**Finite checks.**
- `python3 -I gray-catt-base-fixing-decorations-check-2026-12-22.py` exits 0. It reports 5,461 cone differentials, 36,409 cuts, 81 interval projections and 26,578 strand contexts, as claimed.
- `checker/target/release/kcheck gray-catt-base-fixing-decorations-2026-12-22.ktt` reports 20 items, 0 failed. Both `fail` items are rejected for the stated reasons: the same/split type mismatch, and "(DES) needs v inv".

**Instances (I) and (II), every finite Γ and every n (analysis §§2–4): pass.**
- *§1 (elementary horn).* D_r → E_{r+1} is a trivial cofibration by FHM 2511.09849, Props. 4.1.2 and 4.4.2, in a native hom. These are the propositions r5 Appendix E5 uses for the L transfer. The vertex pull-back for coinciding vertices is correct, because restriction to selected homs preserves equifibrations.
- *§2 (two tops).* This is the key new idea. The prism is compared with a context S that has **two independent copies** of the top atom, before the prism is made invertible. Two inputs make it work:
  - Duplicating the last basis element keeps strong Steiner. The two copies have identical incidences and none with each other.
  - In the disk, the missing atom sits at the first vertex and the sink, so no other words contain it. Hence the homwise strong Steiner theorem applies, as `unified-engine.md` §5.3 "Theorem HSS" does.

  The collapse computation for the faces of k (one endpoint term of coefficient one on each side, the rest killed by projection) is checked by the script for m, d ≤ 8. The containment and equality argument via unitality and strong loop-freeness proves it in general. The gluing-of-spans step is correct, and it uses only cofibrant pushouts and the cube lemma. This avoids any transport against a directed cell, which is exactly where Proposition U4.6-rel failed.
- *§3 (generic heads).* The cone extension (1) is a positive augmented chain map, associative under subdivision and natural in blocks. The script checks this exhaustively up to length 6 and degree 3, and the two-block computation proves it in general. The heads are chosen by FULL in the marked comparison context, with identity collapsed image, one field at a time. **Q2(a) follows for every pasting Q and n.**
- *§4 (descent and Morita).* M(Γ) is built by pushouts of the disk inclusion along the combined data, with no relations on earlier entries. So i₁ and i₂ are trivial cofibrations under B, for **every** Γ: coherence of Γ is never used, and the R3 hom (x, z) stays fixed. Then:
  - the retractions r_i come from lifting against terminal fibrations, and σ = r₂i₁, τ = r₁i₂;
  - the relative homotopies come from a path object under A₂.

  This is correct. The Morita form for initial models and representing objects follows by transport along natural equivalences of mapping spaces. **Q2(b) holds.**

**General Q1 with the prompt's quantifier: false (comparisons §§1–4). Pass.**
- The two systems differ only in where P_a sits in A_f ⊗ A_f, as P ⊗ 1 ("same") or 1 ⊗ P ("split"), with k(f, g) decorated by B_f ⊗ 1 in both.
- Over any pasting substitution the comparison may use the Eckmann–Hilton swap at M(f, g), or the identity. The swap is needed for h and fails for k, but over a pasting both cannot apply at once with a free P_a, because a 2-term a : f ⇒ f over a pasting is never a variable. This step was checked.
- On the 3-vertex base with a : f ⇒ f and b : h(a, g) → k(f, g), both apply.
- The count target forces any base-fixing equivalence to preserve the all-ones assignment, since mutually inverse ℕ-matrices are permutations.
- The strand model then distinguishes profile (2, 0) from (1, 1). The 4-endomorphism counts are positive only with a two-dot strand. This was checked: juxtaposition and composition never split a strand, so the condition is stable. The model is a valid target through r2 Part VI's single-active-slice construction.
- **So the pasting-pointwise hypothesis of the prompt's §1 does not suffice.**

**Coherent version (comparisons §5): pass at argument level.** A homotopy coherent natural equivalence of the decoration functors on free pastings, under the undecorated one, gives Q1 for every finite computad. The two ingredients are:
- finality of globular labellings, proved by initial factorizations through the generic strict arity;
- the bar resolution (3) with the explicit horn pairing.

The pairing argument (pair t with its extra lift, attach in increasing lower dimension, with d₀ landing in earlier blocks) was read and found correct. It is more machinery than the instances need. The instances do not depend on it.

**Relation to the in-house sketch.** The sketch's hypothesis is that there is one fixed generic comparison cylinder per head and per disk type, substituted along every term. That is a strictly natural comparison system, a special case of §5's coherent hypothesis, not the prompt's pointwise one. So the sketch is consistent with the counterexample. Indeed the "same/split" systems admit no such fixed system: the cylinder at M(f, g) is shared by h and k, and it would have to be the swap for one and the identity for the other.
- The sketch's Step 2 (σ by lifting, cylinders on terms by substituting the generic heads) is the response's §4.
- Its Step 1, an L-local equivalence through invertible-horn fillers in padded cylinder form (its check points 1–2), is replaced by the response's §2, which needs neither the padded forms nor a localized structure.

**Consequences** (carried into the notes on 2026-12-22):
- In two-tier L, couni's coTr_n premise is derived syntax over INIT for every finite Γ and every n.
- B23's L reading does **not** follow. The cone side, Cone((Dⁿ)° ⊗ Γ; c)[π], is not yet L-data. The thread "Verify coherence for homwise Steiner diagrams" found this (`notes/reviews/base-fixing-cylinder-lifting-2026-12-22.md` §6), and the response says the same in §5.
- The definition of coTr_n(Γ; c) in L as a decoration is independent of the choice of heads up to base-fixing equivalence, by §3's last paragraph applied to two choices with the same atomic tables.
