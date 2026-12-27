# A first predicate that separates the finite operations

For [the remaining expression question](directed-universe-family-closure.md#2-what-the-finite-mixed-rule-buys).
There is a candidate **negative** answer even with seed 1. Here
is the separating calculation, including why dependent totals
and the outside last test matter. It uses a large cardinal in the
metatheory. There is no large constant, free seed or extra truth
sort in the expression.

I distinguish the sheaf calculation from the soundness of a model
of the entire sheet. The former gives an obstruction in the
indexed reading below. The latter needs the model inputs in §5.
In particular this is not an unconditional syntactic independence
theorem. In the usual full classical model the expression passes.

## 1. The test expression

Use a binary stream s and the proposition

    q(s) = ∃ n in ℕ. ∀ m in ℕ. s(n+m) = 0.

The existential is mere. Write B for the stream object. Form

    C(s) = ∀ t in B. q(t) ∨ (q(t) ⇒ q(s))
    D    = Σ s in B. C(s)
    E    = Σ d in D. q(s_d)
    e    : E → D.

The disjunction is truncated. C asks for q(s) to contain every
proper test in this list, in the local sense of the formula.
Use the **least proposition** P with the operation

    (Σ d in D. (E_d → P)) → P.                           (∗)

Here are details on the syntax. All of B,D,E,e are old data.
Use the cartesian function object for streams, the number recursor
for addition and pullbacks for equality. Relative products of
groupoids are last structures with a leg to the base and evaluation
on the fixed extension. Use the relative image of a projection
for mere existence and the image of the coproduct for disjunction.
Implication is the function between propositions in the same
slice. These constructions only require the ordinary number and
finite types as starting objects. No quantifier ranges over all
subobjects. In (∗) use an ordinary first monic groupoid over 1
with one operation from the last carrier

    W,   d : W → D,   h : W ×_D E → P.

The outer sort occurs only in the target. Use the same relative
monicity data as in the [interior first test](directed-universe-family-carriers.md#4-the-first-test-uses-only-the-candidate).
The recursor into another such proposition gives leastness.

One detail about fixed slots is important. D and E in this last
extension are fixed. One cannot simply traverse a fixed slot
again. To test the **scheme**, request ordinary expression closure
on each construction in dependency order over 1, taking all
carriers needed later. Each fixed slot now has evidence from
a preceding use or the original finite list. Expand the old
definitions, including all intermediate bases of relative
constructions, in that order. All are closed ordinary expressions
from the empty old prefix. Thus if the scheme is admissible it
gives P in the very same family. It is enough to contradict this
finite consequence. There is no need for an extra declaration
with a chosen nonconstant seed.

## 2. The site and the jump

Take a strongly inaccessible κ with the tree property. Use
classical choice externally. There are stages α ≤ κ. At each
α < κ attach countably many fresh isolated points (α,n).
Let U_α contain the stages through α and all isolated points
attached through α. There are no new isolated points at κ.
Use the following basis of opens, with the ordinary inclusion
maps.

* Single isolated points.
* U_α minus any finite set of isolated points.

The indicated sets are closed under nonempty intersections of
two. A cover of a basic stage neighbourhood contains a neighbourhood
of the same stage missing at most finitely many more points. It
refines to a disjoint split into that smaller neighbourhood and
the missing singletons. This also describes the topology at κ.
In particular the lower stages together do **not** cover κ.

Use ordinary sheaf truth on this space. For any stream on a basic
neighbourhood, each bit is constant on its stages and agrees
with that constant off finitely many isolated points. Indeed the
fibre of its value at the greatest stage is open. Hence all
exceptions of the whole stream lie on countably many isolated
points.

At a singleton P holds. Choose the constant one stream. Its q
is false, C holds by classical truth there, and the premise on
the empty fibre is automatic. Induct on α < κ. On U_α let bit
n be one just at (α,n). This is a section since a singleton is
clopen. Its q holds on every singleton and every earlier U_β,
but fails at α. No deletion of finitely many points makes the
stream uniformly eventually zero. For each t, at α either q(t)
holds locally or its truth open misses α and is therefore
contained in q(s). At every other point q(s) holds. This proves
C(s), also on all smaller opens for variable t. The induction
hypothesis supplies P on q(s). Apply (∗).

At κ a stream s satisfying C necessarily satisfies q there.
Indeed, on any basic neighbourhood of κ and for any β < κ,
choose a γ strictly between β and κ avoiding the finitely many
deletions. Use the preceding single-bit construction on the
γ leaves, now on the whole neighbourhood. Its q fails at κ and
holds on U_β within that neighbourhood. By C, on a possibly
smaller neighbourhood of κ we have q(t) ⇒ q(s). That
neighbourhood still contains the stage β. Thus q(s) holds at
every earlier stage.

To see that this forces q(s) at κ, bound the countably many
exceptional leaves of s strictly below some δ < κ. Eventual
vanishing near δ gives one tail bound outside finitely many
leaves through δ. The default bits on that tail vanish, so
the same bound and finite deletion work all the way to κ.

Consequently the open complement of the top stage is an algebra
for (∗). At κ any proposed d has q(s_d) locally there, so the
required implication to that open cannot hold there. Elsewhere
the conclusion already holds. Leastness and the induction give

    P(U_α) = 1 for α < κ,       P(U_κ) = 0.

This is the obstruction. Individual observations q(s) cannot
jump this way. Induction uses a different s at each stage.

## 3. The limit invariant

Work in sheaves of inductive ω-categories, with space-valued
sheaves as groupoids. At a basic open V require the following of
a value X over V.

1. On every basic W inside V away from κ its sections are
   κ-small, including at isolated points.
2. On W containing κ require

       X(W) → lim_{α<κ} X(W ∩ U_α)

   to be an equivalence. Ignore an initial segment if convenient.

For a family test **every** basic open and **every** section
of its parameter groupoid there, on the pulled-back value.
These conditions are local. For a disjoint finite split take
products, with the missing singletons eventually included.
In particular they define a subobject of a classifier of
sufficiently small sheaves. The limit condition says exactly
that maps from the punctured W into X extend uniquely with
comparison, since the punctured W is the increasing union of
the lower pieces. It is stronger than sheaf descent on this
site. P fails it.

Here is the compactness fact used for the non-limit operations.
Use accessible presentations fixed below κ, increasing κ if
necessary.

**Tower lemma.** In spaces, limits of inverse κ-towers of
κ-small spaces commute with colimits of a fixed κ-small shape
of such towers. Hence an accessible functor between presentable
categories presented below κ, with accessibility data below κ,
preserves these tower limits on κ-small presentations.

Here are proof details. A tower of nonempty sets of size below κ
has a thread by the tree property, using restriction as ancestry.
This works on tails. Ordinary limits of such small-level towers
of sets commute with colimits of a fixed small category. For
surjectivity take the sets of representatives of a compatible
class at each stage. For injectivity take the sets of finite
zigzags with prescribed ends, retaining the zigzag shape. A
thread gives a single zigzag. Levels have size below κ. Empty
levels in the original diagrams cause no problem.

For spaces use strict inverse diagrams of simplicial sets.
The strict limit on small levels preserves levelwise weak
equivalences. Indeed Ex∞ commutes with this limit by finite
limits and the countable colimit calculation. The limit of
Kan levels is Kan by applying the thread argument to fillers.
Components and based homotopy groups commute with the limit
by threading representatives and homotopies on fixed finite
simplicial probes. Thus strict limit computes homotopy limit
by comparison with inverse fibrant replacement. At any stage
below κ the matching diagram has size below κ, so the replacement
can still be taken small. For a diagram of towers use simplicial
replacement for the homotopy colimit. In each degree the indexing
strings form a fixed small set, and diagonal commutes with
limits. This gives the space claim. Equivalently use a small
simplicial presentation of the indexing category and the two-sided
bar construction, with the same argument on strings and mapping
simplices. Strict diagrams here use the usual rectification of
space diagrams, with small replacements on the initial segments
by restriction to predecessors.

For the accessible version test the output by maps from a small
generating collection of compact objects at a sufficiently large
regular accessibility rank below κ. Each resulting space-valued
functor is a small colimit of covariant representables by left
Kan extension from the compact objects at that rank. The weights,
index and mapping spaces on small inputs fit below κ. Apply
the space claim and preservation of limits by representables.
This proof needs smallness of the **levels**, never smallness
of the terminal limit.

There is a site qualification. Pointwise application of a
finite-arity accessible operation H to sections need not be a
sheaf. For operations computed by subsequent sheafification use,
on W, the filtered colimit over finite sets J of isolated points
of W of

    H(inputs on W minus J) × ∏_{j in J} H(inputs on j).

The arrows split off more points. This computes reflection
because the splits generate the covers, filtered colimits commute
with finite products in the presentation, and any map into a
sheaf factors by its split comparisons. The formula still commutes
with the tower. At level α use finite subsets of W ∩ U_α, and
restrict a subset by intersection at earlier stages. A compatible
thread of finite subsets is a finite subset of W. Otherwise a
countably infinite subset would already occur at one earlier
stage by regularity. In simplicial replacement a compatible
string is therefore a string of global finite subsets. For each
such fixed string the tower lemma applies to its value, since
the deleted points are eventually all present. In detail one
may compute this filtered colimit on each space probe of a
presheaf presentation with local objects closed under filtered
colimits. Alternatively in an accessible localization use the
bar construction in presheaves followed by the fixed localization,
which itself satisfies the tower lemma. The variable strings
commute with the strict limit degree by degree by the finite
subset argument. One can use strict space diagrams on pairs
(stage, string), restricting strings by intersection. For
small models at a pair, all lower stages and all faces and
restrictions of its finite string fit below κ. This accounts
for covers at the top as well as those below it.

## 4. Checking the worked list, including leastness

Take the [finite list](directed-universe-family-example.md#1-a-finite-signature)
with seed 1. The following checks specify the operations used in
this interpretation.

* The constant finite sets and ℕ have the invariant. On W a
  locally constant section is constant except on finitely many
  leaves, and compatible finite exceptional sets stay finite.
  Pullbacks and Core use limits or the sectionwise core. For
  components of Core take sheafified components. For coproduct,
  pushout and Gray tensor use the sheafification calculation of
  §3 with the corresponding accessible operation. All local
  sizes below κ stay small by the same formulas.
* For the cartesian function object test with any ordinary
  probe L. Over W its L-points are maps from L times the source
  to the target, with L interpreted constantly. A map over
  punctured W extends uniquely. Indeed the target is right Kan
  extended from the punctured basis by condition 2 on every
  smaller neighbourhood. Use the mapping adjunction, with no
  extension requirement on the source. On lower stages the
  whole local site is κ-small. For homs use the walking-arrow
  cotensor and the endpoint pullback.
* For a dependent total over a groupoid the extension argument
  is first on the base section, then on the pulled-back fibre.
  For a directed base use the same argument on finite free
  shapes L. After extending the base map L → B, a lift is a
  section of the pulled-back cocartesian family on L. Its
  values at vertices are right Kan extended. More explicitly
  work on the punctured basis and right Kan extend the diagram
  of values and transport on L. Straightening over the fixed
  shape identifies its limit with the limit of the total
  categories **over L**, since limits of cocartesian families
  with lift-preserving maps are created over the base. To see
  this, take the compatible lifts of a fixed arrow, whose
  choices are contractible, and take limits of the mapping
  pullback tests for those lifts. The fibre comparisons at
  vertices therefore give the comparison of pulled-back
  totals. Taking sections over L gives the desired comparison.
  This argument uses the indexed interpretation of the given
  family classifier. At a basic open its classified maps are
  actual families with restriction preserving lifts. Below κ
  the base and all its values are small there, so is their
  total.
* For a run with observations satisfying the invariant, all
  state cores satisfy it. At every pair of points on any open
  the hom occurs locally among the states. Thus all finite
  iterated hom cores satisfy the invariant by locality and
  restriction. For the top comparison the core is already an
  equivalence. At two **given** endpoints its map on homs is
  the tower comparison for that hom, since the endpoint
  calculation commutes with limits. Repeat to every finite
  depth. This detects equivalences in the inductive presentation
  by testing finite cells, or by the finite truncation tower.
  Below κ the same finite hom size argument as in the
  [model calculation](directed-universe-family-gluing.md#2-full-model-existence)
  gives smallness. A local witness at a split suffices since
  the invariant reassembles on that split. This checks outside
  coinduction even for states with a very large index object.

For clarity about the use of the first rule, take a larger
inaccessible λ above the site and κ, and a classifier S of
locally λ-small values. Work in a still larger ambient size.
The preceding checks with just the size condition at λ put
the graphs in S and detect size for outside runs. Compute the
ordinary mixed first predicate T in S. By the
[restriction argument](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas)
it passes its own first test and absorbs outside runs by the
image argument. The locus in S satisfying §3 is an algebra
on that graph by the four checks. Hence T lies in it. There
is no need for a syntactic name for this locus or a primitive
test for continuity. This is an induction in the proposed
model. In particular taking the **least** solution does not
repair the failure. An occurrence of P would imply the invariant
locally and hence globally, contrary to §2.

## 5. Status of the separation

The jump in §2 is a calculation in ordinary sheaves of sets.
The finite-operation argument in §§3–4 uses the indicated
indexed category operations. It explains why neither the usual
inaccessible-cut proof nor an induction using only those
operations in such an indexed setting proves the desired
closure. In particular it tests the **actual** finite list,
unlike a small list omitting powers or totals.

To promote this to independence for the raw syntax one needs
soundness of that syntax for the proposed sheaf interpretation.
Here is the outstanding scope of that assertion.

* Model old contexts and their operations in the presentable
  category of sheaves of inductive ω-categories with the
  reflected pointwise tensor. The split topology makes the
  reflector particularly simple. On each member of a split
  the local comparison is computed after further splits, and
  two finite refinements have a common refinement. This is
  why tensoring a local equivalence should still give a local
  equivalence. One needs the whole shape and cylinder argument,
  including the rules in both gaps.
* Carry the [old structure argument](../../kernel-soundness.md)
  through for this category, including arbitrary term boundaries,
  the naturality rule and linear extensions. Restriction to a
  basic open has right adjoint given by sections on intersections.
  For the specific proposition in §1, the subobject interpretation
  computes the required leastness directly. A general last
  expression cannot just be evaluated on each open separately.
  Already function objects require the smaller opens.
* For descent, an internal family should give sectionwise
  fibrations with restriction preserving lifts by the comma
  algebra tests. Conversely one needs assembly of the sectionwise
  descent data, including the comparisons on restrictions and
  sheafification of the glued base. For a disjoint split, sections
  of the total over a tuple must be products of the corresponding
  sections. Sectionwise descent without this verification does
  not prove the indexed version. The same issue concerns the
  classifier used in the total graph.
* For arbitrary subsequent carrier declarations use bounds
  above the **whole** site and all earlier data. This requires
  the relative accessibility and smallness proof for ordinary
  signatures in sheaves at those larger bounds. There is no
  requirement that arbitrary ordinary signatures preserve the
  special limit at κ. Imposing that condition here would assume
  the issue in dispute.

The old arguments for the full category and for a particular
comma do not by themselves discharge this list. A putative
derivation could use any rule of the sheet and further
declarations, so verifying only the operations appearing in
the conclusion would be insufficient. My conclusion is
conditional. **If** the indicated sheaf model validates the
whole sheet and the family rules, then even closure over 1
for the empty-prefix ordinary expressions fails for the worked
least family. There is then no need to test the harder case of
later parameters. Without that model theorem I would retain
the finite rule for leastness and would not claim it implements
all S139 closures.
