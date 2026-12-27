# Directed universes by relative classification

Response to [the question](directed-universe.md), S139. Paper proposal for the inductive model. The results below distinguish consequences in the old calculus, a proposed extension, and arguments in the model. No change to the kernel is required to use the results with hypotheses.

**For the current design review start with [the proposed rule and its scope](directed-universe-family-current.md).**
The [split construction](directed-universe-family-splitting.md)
handles simultaneous operations with and without unique answers.
See the [comparison interface](directed-universe-family-implementation.md)
and the [closed table and relative canonicity proof](directed-universe-family-table.md).
The [context extension proposal](directed-universe-family-extensions.md)
explains the choice of parameters.
The [common admissibility test](directed-universe-family-admissibility.md)
and [arity formula](directed-universe-family-arity.md)
treat ordinary and monic carriers together. See the
[universe and witness examples](directed-universe-family-admissibility-examples.md).
The [matching and descent proof](directed-universe-family-matching.md)
constructs the required presentations for dependent telescopes.
The [comma calculation](directed-universe-family-contexts.md)
gives the universe entry on arbitrary maps. The
[witness translations](directed-universe-family-localization.md)
give ordinary signatures for two classes of extensions.
These refine the [earlier decision on first judgments](directed-universe-family-decision.md).
The [composition proof](directed-universe-family-composition.md)
and [Core/Hom alternative](directed-universe-family-hom-total.md)
derive directed totals under different hypotheses.
The [checking interface](directed-universe-family-interface.md)
states the finite rules. The earlier approaches below remain
comparisons, not cumulative additions to the proposal.

**For the mathematical universe start with [the oriented universe and its pseudo part](directed-universe-pseudo-part.md).** The terminal vertex gives decoding. Its action detects exactly the pseudo cells. The ordinary classifier has a universal property among cartesian structures retaining those decodings. This is a case of the [general universal property](directed-universe-general-pseudo.md) for actions on incoming representables. The [oriented construction](directed-universe-oriented.md) realizes the whole structure on strings.

**For the rules start with [mere closure and the univalent completion](directed-universe-mere-closure.md).** The new proposal assumes only fibrewise membership and derives unique classification for the completion. The [raw presentation with local choices](directed-universe-raw.md) and the [comparison via unique classification](directed-universe-substitution.md) give two approaches to relative canonicity. The relative universal property below and the [twelve tests](directed-universe-tests.md) apply to the resulting classifier. The [supplement](directed-universe-extensions.md) covers weighted sums, lax enrichment and strength.

**For coinductive generation see [Which last structure gives a universe?](directed-universe-last.md)** The [mixed first and last signature](directed-universe-relative-last.md#4-start-with-a-seed-instead-of-a-lower-family) works inside an ambient classifier. The [closed diagonal](directed-universe-last-diagonal.md) rules out using the classical negative size guard as an unrestricted admission rule.

**For an alternative to a primitive universe scheme** see [family carriers](directed-universe-family-carriers.md). The [worked instance](directed-universe-family-example.md) uses an ordinary seed and a finite signature. The [existence and gluing argument](directed-universe-family-gluing.md) explains the extra strength and the old inputs. For the earlier collection approach to S139 with induction on the same family see the [family signature](directed-universe-family-sheet.md). It uses [collection](directed-universe-family-rows.md) with a [uniform bound and gluing argument](directed-universe-family-rows-proof.md). The [alternative with induction on a restriction](directed-universe-family-closure.md) needs no collection. For the subsequent [choice-independent universal property](directed-universe-family-tests.md), distinguish arbitrary test parameters from the weaker closed instances. One [additional closed assertion](directed-universe-family-closed.md) forces the least cut in full classical models and gives double-negated comparison internally. The [comparison in two ambient answers](directed-universe-family-common.md) is an ordinary construction. These are paper proposals.

**For the unified proposal** see [first and last for a judgment](directed-universe-family-unified.md).
It binds a checked entry in the same way that the carrier can be based on
a judgment. The universe example uses a seed and one such entry.
The [finite check](directed-universe-family-unified-check.py) verifies
624 conditional comparisons and 5,832 run calculations on small supports.
The distinction between certified targets and the full mathematical
universal property remains important.

**For constructive leastness** see [images of diagrams](directed-universe-family-image.md).
The [dense-open counterexample](directed-universe-family-dense.md)
separates the earlier negative proposal from positive induction.
The new proof covers arbitrary algebras for the image operation.
Its [case requirement](directed-universe-family-image-checking.md)
is the main cost of generalizing the source of first. The
[finite substitution rules](directed-universe-family-splicing.md)
suffice for the universe application. For general certificates
see [ordinary sections](directed-universe-family-sections.md).

See also [the hierarchy by declaration order](directed-universe-hierarchy.md), [elimination of local premises along covers](directed-universe-local-descent.md) and [the proof audit](directed-universe-proof-audit.md). The new [dependent elimination argument](directed-universe-dependent.md) proposes to remove the local premises altogether by translating finite derivations into families over groupoids. It uses the same unfolding convention as old canonicity and needs separate review.

The direct pair and the two-tree certificate scheme below are retained as a comparison. They are **not** additional premises of the revised proposal. The [earlier gluing note](directed-universe-gluing.md) supplies the common metatheory inputs and the relative size lemma. Independent readings cover [relative canonicity with local presentations](directed-universe-canonicity-review.md) and [internal coherence](directed-universe-coherence-review.md), subject to the inputs listed there.

## Which classifier?

Use the **pair** (U, p : E → U). Smallness of a given family q over X means the existence of

    c : X → U,   e : q ≡ c* p   over X.

Include the identification. For a single object take X = 1. In the following universal property fix the class independently, e.g. by membership up to mere equivalence in a family F over a groupoid K, tested over Core(X). Require p itself to belong. Require the space of the displayed data to be contractible for every member. Equivalently p is terminal for pullback squares of members. Indeed the fibre of the space of such squares over c is precisely the space of e, by the pullback property. This also proves uniqueness of the pair by composing the two comparison squares. Forgetting the pullback condition gives the terminal identity on 1 whenever points are small.

Use the data as inputs even though they form a property. In a signature use a *fixed* code parameter, or include the comparison to the decoded carrier as an operation with equivalence witnesses. A morphism must commute with that operation up to equivalence. In particular its carrier map is conjugate to the identification of the decoded objects. Merely adding an unconnected witness of a size bound to a carrier would give no such conclusion. No rule below turns an arbitrary varying carrier into a point of a fixed object.

For the general comparison use [the classifier proof](../../directed-classifier.md), §§1–5, with its **effective** descent inputs. Here are details that matter in reading Appendix A.

* At stage zero start with the entire family of cartesian function objects. At the successor the comparison to the next function family is evaluation curried in the fixed source. On the new and old summands it is the identity and the preceding comparison. The gluing datum on the overlap sends (t,h) to t after h. Its graph with an identification of its value projects equivalently to (t,h), since the variable value together with its identification contracts. This is why the evaluation compatibility χ in the linked signature is needed. The marked square must be the actual naturality square of g with inverse witnesses. An independent identification of the same edges need not invert that square.
* For source k let z be the identity generator. The transition e from the next copy to the preceding one acts by an equivalence on E and on each T by the evaluation description. Thus both descend through localization. For a test family Q, a transport-preserving map out of T supplies z_n in Q over copy n with e_n acting from z_{n+1} to z_n. Conversely send t at stage n to transport of z_{n+1} along g_t. The marked square gives transport compatibility. Applying it to g_t itself, using transport of the identity to t, gives g at the included t equal up to the specified comparison to e_{n+1} followed by the included g_t. This is exactly compatibility of the formulas on adjacent stages. These operations are inverse by the same square and evaluation at the identity. They work with a test parameter throughout. The tower of choices projects equivalently to z₀ since every transition is invertible. This proves representability and identifies the hom comparison with transport.
* The full locus of objects merely in the image contains each stage by its presentation, including the inverted cells, and hence the localization. Extend the hom comparison by this cover. For q form the object Cl of x,y and an equivalence from q_x to E_y as in §3 of the linked proof. Its arrows over u with given endpoints are the fibre of the hom comparison at the conjugated transport of u. This calculation uses **maps** descent for equivalences on a cylinder, including parameters. Hence Cl → X is fully faithful. Its core hits every point by membership, so it is an equivalence. Sections are exactly classifying data, giving contractibility without a choice of representatives.

Thus one can instead start with a family satisfying (dua), as an equivalence of families over the pair of cores. The last bullet applies verbatim. Conversely classification applied to the suspension of a variable Y identifies maps from Y into the hom with families on the suspension with fixed end identifications. By the suspension calculation these are Y-parametrized functors. This gives (dua), with the comparison fixed by transport. Composition and units follow by composing lifts. Equivalently classify p in the classifier of its core restriction. The comparison is fully faithful by the two transport comparisons and essentially surjective by the cover. This proves agreement **relative to the same class**. There is no uniqueness from closure alone. Two different inaccessible bounds give different classes, distinguished already by discrete sets. An enrichment fixed point without a bound and decoding comparison supplies no such selection.

## A scheme of closed declarations

Here is one way to avoid adding any new open term constructor. Use levels i natural numbers, written explicitly. Use the following declaration templates in order. A block stands for successive fresh constants of the indicated types, with dependencies replaced by the preceding constants. All are closed and can only be used by ordinary weakening and substitution. Inv below always expands to separate left and right inverses and their invertible laws, including at maps in a slice.

1. Declare U_i, E_i : ⋆, p_i : E_i → U_i, the lift data of §2 for p_i, and Inv of transport from the hom family to the cartesian functor family over Core(U_i)². Use the kernel's universal arrow and evaluation to form transport. This is a single comparison of total objects over the base.
2. For a closed groupoid P and a certified small expression A over P declare

       a : P → U_i
       e : A → a* E_i  over P
       Inv_P(e).

   Here and below a map over the base includes its triangle of type ≡. Equivalently use an equivalence in the slice. Use the following *formation certificate*, a finite tree, for the second premise.
   * A pullback of p_i along a supplied P → U_i is a leaf. A constant family on U_j or E_j for j < i is a leaf. Weakening along a supplied map of closed groupoids is allowed.
   * Use a first or last signature in the slice over P, taking any of its carrier outputs. Supply the expanded old displayed signature and its typing derivation. Check the original signature grammar, including its polarity and linearity tests, **fibrewise**. Each external object slot in the fibre grammar must be filled by a certified family over P. Bound sorts and their legal uses are local variables of this grammar. Nested signatures obey the same test. Maps, multimaps and cells between the indicated inputs are supplied over P, with their usual types. The base is indexing only. In particular a constant object slot containing P requires its own certificate. Relative tensor means tensor in the fibres, with common groupoid parameter. One presentation is to pull the external tensor over P ⊗ P back along the diagonal using P ⊗ P ≃ P × P. Use the usual displayed signature presentation, with all inputs at the same index and all equations over that index.
   * For certified A over P and any supplied c : A → U_i take the composite of c* p_i → A with A → P. No smallness test on the syntax of c.

   Include the expanded old presentations of derived operations. For instance the empty and pointed free presentations need no external object slot. For a family q already identified with c* p_i transport the answer along the supplied identification. No new certificate is needed for q.
3. Names contain the template, level, and full finite instantiation including derivations of the old judgements and certificates. References are to earlier declarations in a finite acyclic dependency graph. Check each inference and its boundaries locally, reject cycles, compare expanded names literally modulo binder renaming. There is no search for a certificate, level, equivalence or signature. In particular a declaration cannot be reinterpreted by substituting into its name. The type is unique by inspection of the template and the old uniqueness theorem. No conversion is added.

### Checking the index discipline

Here are more precise instructions for the signature clause. Use two trees, the fibre presentation and its expansion. Retain the old raw annotations of [the kernel sheet](../../../spec/kernel-summary.md), including the fixed and open positions. The following is a syntax check on the trees. An arbitrary well-typed signature on total spaces with a projection to P does not pass it.

* Start a separate object grammar at the index. Its constants are names from the certificate environment, its variables are the sorts currently bound, and its two recursive nodes are first and last with an output position. There is no token for the ambient P in this grammar. A fixed position accepts only an expression independent of the surrounding sorts. A first entry ends in a bound sort. A last entry has the one linear sort or its allowed extension by fixed data, with fixed objects beside it. For cells inspect the type of the parallel ends. Retain the sheet's restrictions on the bases of displayed sorts and on nested signatures. For a sort over a fibre object D use its map to the total of D followed by D → P. D must itself pass the fixed-position test.
* Compare the expansion recursively. A variable is its total with its projection, a constant is the total in its certificate, the unit at the index is P with the identity, and a list of inputs is their external tensor pulled back to the common index (the empty list gives the unit). For a map require the displayed triangle to that **same** projection, for a cell the displayed higher comparison over its previously checked boundary. For first structures use the sheet's based entries. For last structures include the projection to P as a leg of the cone and impose the triangles and their higher boundaries. A linear input with a fixed companion uses the extension by the companion over P. For several companions the common-index domain is the indicated pullback, with its old typed presentation as a linear source supplied. Expand nested constructors recursively, retaining the projections on their outputs. The certificate must contain the old typing tree for the resulting presentation. Compare expressions after expansion by raw syntax, with explicit transports for every change of presentation.
* In particular **boundary expressions involving bound sorts** must be fibre expressions too. Check them before expansion with a single common formal index, using the earlier operations at that index. External coefficient maps between fixed positions may be supplied as arbitrary maps over P. A term referring to a bound operation on the entire total, for example evaluating it at a different index and returning the result at the original one, is not an external coefficient. It has no such fibre tree. For each rule used in a boundary include its displayed expansion with the same indexed inputs and output. Reindexing of external coefficients happens before starting this tree. This prevents dependencies between the problems at different indices. Maps such as c in the separate total clause are harmless because that clause only pulls back the already small fibres.
* As a check, the unary function family over P has a projection W → P and evaluation W ×_P A → B over P. Its sole linear extension is by A → P. The constant family of functions from the whole groupoid P to 2 would require a separate certificate for the constant domain P × P → P. The identity P → P only codes a point in each fibre.

The scheme is for **presented** operations. It makes no rule for inferring that an arbitrary unannotated total-space term is the display of a fibre operation. At the point index the old ordinary signature itself supplies the fibre tree, with the unitors in its display. In uses of a new derived notation the obligation is to give its old presentation with these annotations. The separate derivation requirement matters especially for extensions of a linear source, where an arbitrary pullback is not an allowed source.

### Applying the declarations

To apply the scheme with parameters, build P *once* as the core of their object of presentations. For a list of small objects start with a product of cores, with the universal decoded families. For a map slot take the relative function object and its core over the preceding groupoid, for a cell slot the corresponding relative hom with the specified ends, using the Gray closed hom for lax cells. Pull earlier families back. A code diagram on a decoded A uses the relative Fun(A,U_i) in the same fashion. These parameter objects may be large. A context instance gives a point of P by introduction. Restrict the closed comparison along it. This works for maps and equations involving parameters that are themselves terms. For the family clause take P to parametrize a code and a diagram on its decoding. For a mixed operation add all its external objects before the map slots. No reification of an open context as a directed category is involved.

This is a scheme of hypotheses, finite in each proof. In particular the function and total declarations give the proposed Γ_U with K = Core(U_i). For raw K the same recursion works if its operations are supplied. Mere membership gives operations into the completed classifier, generally no section back into K. At a groupoid base the family clause also handles an arbitrary map with small fibres once classified. It does not assert that an arbitrary map over a directed base is cocartesian.

**Compatibility.** Any finite derivation abstracts back to an old derivation over a telescope of the declarations in dependency order. Induct over the derivation, moving the telescope before every local context. In (nat) all the new symbols are thus in Γ, including the whole operation on the parameter groupoid. The signature and variance tests are unchanged. The same argument applies to (eqv), descent, images and substitutions. This reduces soundness to realizing the telescope and rules out O1 even for nested uses of (nat). Abstraction alone proves no closed canonicity theorem.

**Size interpretation.** Work in an ambient larger universe, with an increasing sequence of strongly inaccessible bounds κ_i (a finite prefix suffices for a bounded derivation). Interpret p_i by the universal cocartesian family of the prompt §4.1, with the stated variance. At a groupoid index the displayed constructions are pointwise. For a universal structure this follows by taking the fibrewise universal choices, which transport along equivalences with contractible choices of comparison, and applying their universal properties to indexed cones. Equivalently take the limit of the contractible spaces of universal comparisons over the index groupoid. Use the old soundness theorem *inside* the smaller set universe on each fibre. For last structures one needs that the resulting object is also terminal against large tests. For accessible coalgebra presentations this follows by writing a large coalgebra as a filtered colimit of small ones, as detailed in the companion discussion. The family clause is regularity applied to a small sum. Classify the result over P by straightening. Only the fibres need meet the bound. This interprets all comparisons simultaneously, since classification with its identification is contractible.

For cumulativity classify p_i at level i+1 using its small fibres. The induced inclusion is fully faithful by transport. The code for U_i itself comes from the lower-level leaf at P = 1. Longer inclusions agree by uniqueness of classification. There is no self-code rule. The scheme gives closure on cores even for Gray tensor. To upgrade it to a directed map one must exhibit transport over the directed parameter object. For products use the external product of families. For Gray tensor the walking square of O4 forbids the proposed upgrade.
