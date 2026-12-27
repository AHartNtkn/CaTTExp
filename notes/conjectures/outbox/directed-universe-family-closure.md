# How much of S139 follows from family carriers?

For [the mixed rule](directed-universe-family-carriers.md) and
[literal mere closure](directed-universe-mere-closure.md#one-change-to-the-closure-rule).
There are two results. The first isolates an exact remaining
obligation for the **unchanged** finite rule. The second gives a
generalized carrier rule which does recover every instance, at
the cost of moving the first test to a subfamily. The second
result changes the assumptions. I do not have a derivation of the
remaining obligation for the finite universe signature alone.

For a subsequent obstruction with the **full finite list** see
[the limit test](directed-universe-family-limit.md). The [split-site soundness argument](directed-universe-family-sheaves.md)
gives a relative independence result for a specific instance
with all fixed inputs already represented.

For a third option see [collection in a first signature](directed-universe-family-rows.md). It changes the finite problem and keeps induction on the answer relative to a common bound operation.

## 1. A reduction in both directions

Fix any closed family F on K. Write X ≤ F for the relative
representation image test on a family X over a groupoid. At one
object write M_F. Keep any seed evidence fixed. All the tests
below are on closed diagrams in the current table, including
diagrams that use previous applications. Consider these two tests.

* **Ordinary expressions.** Given X over a groupoid P, at its
  generic point give an identification of the fibre with one
  selected carrier of an ordinary first or last signature. Give
  M_F at each external object position in the sense of the
  [signature traversal](directed-universe-closure.md#the-proposed-sheet).
  Conclude X ≤ F. Call this E.
* **One graph.** Take the [dependent total production](directed-universe-family-signatures.md#2-productions)
  at F. Give just its output inclusion in F, once. Call this Σ.

Then the whole literal S139 closure scheme is equivalent to E and Σ.
This assertion works for raw F, even with duplicate labels.

**From literal closure.** For E use the identity over the total
of X. Its fibres have the empty last presentation on one carrier.
For Σ use the actual universal diagram

    N → L → J

of the graph. An instance is a label k and a diagram on F_k
in the directed classifier of F, with equivalences as changes of
instance. Over J the base is pulled back from F. Over L the
family is pulled back by evaluation. At a generic instance the
label and comparison give base membership. At a generic point of
L, evaluation gives a classifier point, hence mere membership by
the [image comparison](directed-universe-mere-closure.md#the-comparison)
applied to its core. These are the two external-object
presentations. The evaluation family has the required fibration.
The conclusion for this single closed diagram is Σ.

**Conversely.** E covers even a presentation which stops at an
external object W. Use the last carrier with one outgoing map to
W. The identity on W is terminal in this slice, giving the
required old identification. Thus the same one witness suffices.
Given the literal premises for A → B → P, apply E twice.

1. Get B ≤ F over P.
2. Get A restricted to Core(B) ≤ F over Core(B). Substitute
   the generic core point followed by the inclusion in the second
   presentation and use the pullback fibre comparison.

There is no abstraction of a generic signature into a diagram
here. The two diagrams already exist. By the
[given-family theorem](../../directed-classifier.md) the second
inclusion classifies the entire cocartesian family on B. For
the first inclusion work over the cover Rep_F(B) → P. There
the base has an actual label with identification. Transport the
classified diagram across this identification. This gives a map
of the cover to J with identification of the pulled-back output
with the required total. Pull back Σ. The membership subobject
of P now contains the cover, so is all of P. This proves the
relative image conclusion. At no point was a section of a raw
cover chosen. For a separated F the first cover is already an
equivalence.

The reductions preserve declaration order. With literal closure
one may install Σ immediately after generation. In reverse, the
two E instances use only the old premises, and subsequent slot
witnesses use the derived conclusion. The seed is a separate
nullary production in both readings. Equivalences used in the
argument carry inverse laws and are never conversions.

## 2. What the finite mixed rule buys

For [the worked signature](directed-universe-family-example.md)
Σ is literally a summand of (gen). Thus E is **necessary and
sufficient** for the missing scheme. One need not solve a second
problem about assembling arbitrary dependent signature boundaries
along directed arrows. Even E can be tested without mentioning
the output category as a state of a recursive coalgebra, as follows.

Given X over P, the following are equivalent for this signature.

* X ≤ F.
* There exists a closed family Y with X ≤ Y, Core(Y) ≤ F and
  Hom(Y) ≤ Y, using all points and pairs in the last two tests.

Forwards take Y = F. Backwards adjoin (last) for Y and compose.
In particular to solve E it suffices to produce such diagrams
uniformly from ordinary presentations. The observation premise
is an actual membership test. A size derivation for Core(Y)
cannot be passed in that position.

Here is a useful class of later operations already available.
For a classified family of maps V → W between classified values,
the object of sections is the fibre of

    Fun(W,V) → Fun(W,W)

at the identity. Use the two function instances and a pullback
against the point. The calculation works over any groupoid of
parameters carrying this diagram. Thus one gets dependent products
of classified families on classified groupoids by Σ followed by
this calculation, including products indexed by a variable
classified discrete object. For a directed base the same formula
gives all sections. A restriction to lift-preserving sections
would need its own argument.

There is a genuine limit to a proof by the **form** of the rules.
Take just the three constants and Core, Hom of
[the corrected example](directed-universe-family-example.md#3-why-the-outside-rule-is-essential).
In the full model the actual mixed solution has cores with at
most two components. Indeed take the last part of the small
ambient family whose cores are discrete of size at most two at
every finite hom depth. It contains the seeds, is stable under
Core and Hom, and absorbs every run observing it. By firstness
the solution lies in it. The ordinary first coproduct 2 ⊔ 1
therefore fails E. This refutes an argument using only the
mixed universal property and the presence of the coefficients.
It does **not** refute E for the richer worked signature.
In fact [the full-model computation](directed-universe-family-gluing.md#2-full-model-existence)
and the old size lemma validate E there. A countermodel to
derivability for that signature would have to go beyond that
calculation.

Even Σ alone with mixed firstness does not imply E. Use identity
observation, no successors, constants 0 and 1 and Σ. The separated
support of 0 and 1 solves this problem. A total has empty base
or is equivalent to its only fibre. The outside test reduces to
membership and firstness follows from the constants. The first
coproduct 1 ⊔ 1 is missing.

## 3. Allowing later productions

Here is one alternative if full coverage is required. Distinguish
a family **closed under** a list of operations from the **first**
such family. Use the same finite production and observation
checks. In a declaration for closure take (gen) and the outside
(last) with bound the answer itself. Permit also the following
form of production, checked at use, in place of requiring a
uniform graph for every production.

    X a closed family over a groupoid
    at its generic point, a local bound from F for the fibre
    ────────────────────────────────────────────────────────
    X ≤ F

Use the [existing bound tree](directed-universe-family-signatures.md#1-bounds-relative-to-inputs)
with F as resource family. For the application here **delete**
the total clause and use only the seed as fixed coefficient.
In particular the index and total of F are unavailable as
leaves. A restricted version suffices, with just one ordinary
expression, its comparison, and occurrence leaves at its fixed
slots. This version is exactly E. The rule gives no map from
the index to the labels and has no output in an open context.

This is a new use of a bound tree. The finite rule checked a
tree for the output of a supplied graph and took that graph
through the first construction. Here a later closed production
needs no graph on arbitrary families. The cost is real. Even
the restricted version supplies the entire ordinary-expression
part of S139. Calling it a size lemma would hide an assumption.

Keep (last) unchanged. Its two initial tests still give
[separation](directed-universe-family-carriers.md#3-why-the-last-comparison-suffices).
With the seed, Σ and the restricted version, §1 now proves
literal closure at **one fixed answer** for every subsequent
table. The general argument uses no ambient classifier in the
rules. One can choose Core and Hom to retain outside coinduction.
With identity observation and no successors one gets just
separation on the support from the outside tests. In neither
case is this an equivalence of theories with arbitrary raw S139
families. The output rule agrees, whereas separation excludes
duplicate labels.

## 4. Where firstness goes

There is no (first) on the whole answer U of §3. There is a
derived **genuine mixed first solution** for every finite problem
supported in U with the same observations and successors. In
particular this recovers the original finite universe declaration
inside U. It also works for later finite graphs Δ with their
restriction proofs and a supplied Δ(U) ≤ U. No comparison of
parameter spaces of different graphs is required.

Classify the graph on U by separation, and compute the ordinary
mixed first predicate T inside U for Δ, O, D. Write V for U
restricted to T. The [two restriction lemmas](directed-universe-family-gluing.md#1-two-internal-restriction-lemmas)
give (gen) and (first) for V. For the remaining outside test
take a closed X with O(X) ≤ V and D(X) ≤ X. By composition
it passes the outside test for U. Classify it there and take the
image of the label map. The image observes T and recurs in
itself, by pulling its cover back to each position and descending
the membership propositions. Hence it lies in Run_U(T), which
lies in T. The resulting comparison to V is unique with its
identification by separation. This proves (last), even for
sources formed after the restriction. The
[absolute first comparison](directed-universe-family-carriers.md#5-absolute-first-comparison)
now applies, including against solutions outside U.

For two lists one can use their finite sum when both are
supported. The smaller solutions map into the combined one by
firstness. These maps are unique over decoding. This does not
identify U with any one restriction. For example in a full
model with two adequate inaccessibles, choose U at the larger
one and use the worked finite list. U satisfies every local
production by the size lemma. Its restriction is at the smaller
cut if that is the first adequate one. Thus identifying the two
cannot be a general final step in a proof of E for V. Neither
does this show that V fails E.

## 5. Relative canonicity of the change

This argument is for §3, independently of whether E follows for
the original finite solution. Assume the
[old inputs and size conventions](directed-universe-family-gluing.md#3-inputs-to-the-relative-proof)
throughout. In the full model take all values below an adequate
inaccessible. The production bounds and the bounds from the
parent give (gen). Size detection gives (last). A later local
production is valid by the old size lemma with the indicated
leaves. The proof bound for the declaration stays fixed. Later
parameters need not fit in it, only the indicated coefficients
and the fibres certified by occurrence. As in the original
argument this uses the size theorem for arbitrary well-typed
ends under the stated presentation hypotheses.

In the comma take the **whole** auxiliary family S of
[triples](directed-universe-family-gluing.md#4-a-supply-of-relative-values)
over the prescribed syntactic answer. Use the same fixed finite
syntax, choosing room for the G-values and earlier coefficients
as in that proof. The syntactic separation proof uses only
(gen) and the two initial tests. The graph classifications lift
by §4 of that proof. Each closed outside test lifts directly
by size detection and the representation calculation into S.
In particular no semantic membership assertion in a smaller
first predicate is needed.

For a later local production evaluate the generic premise at
each semantic point **with its comparison**. At an occurrence
leaf the input direction of the glued image lemma gives mere
semantic occurrence among the small decodings of S. Transport
and the relative size lemma therefore give a small semantic
fibre. The syntactic comparison comes from the new syntactic
image entry and syntactic separation. The triple calculation
now gives a glued representation over the whole parameter
groupoid. Its section implies the required glued image inverse,
whose projection agrees with the prescribed entry by uniqueness.
The new entry is used only in syntax here. Its semantic size
argument uses preceding entries exclusively. All the heads
are closed, so the same constant cylinders and old readout
apply in dependency order. The construction of §4 above uses
ordinary structures and subsequent outside tests, already
covered by these cases.

This is exactly where [review one](directed-universe-family-review-one.md)
and [review two](directed-universe-family-review-two.md) matter.
For the original finite rule the triples lift (last) but can
fail (first). Restricting the triples repairs firstness. For an
arbitrary later production the size argument gives a map into
the triples, without a proof that its image lies in that
restriction. Consequently this proof does **not** justify
appending local productions to the original least answer.

## 6. Design conclusion

If firstness of the very family receiving all later closures
is essential, keep the finite proposal separate and see the
[obstruction to E for the worked signature](directed-universe-family-sheaves.md#8-one-specific-independent-judgment). If full S139 is essential, §3
with the restricted production and the single total graph
suffices. One can recover the finite mixed problems by §4.
For S139 alone there is no saving in trusted assumptions from
renaming E. The benefit of this formulation is that it isolates
ordinary expression closure, uses the ordinary graph machinery
for dependence and pinpoints which leastness claim is justified.
