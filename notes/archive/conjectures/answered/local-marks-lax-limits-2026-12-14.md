# Which conditions on objects survive genuine lax limits? Entry-stability, cotensor hulls, and the Split case

*A self-contained problem. §1 fixes notation, and §2 lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, at the permanent links below (each file is a problem statement followed by researcher responses). They are cited in brackets:*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards, base equations (7)–(18)).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V).*
- *[S] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/inner-split-family-2026-12-14.md>: the family Split; admissibility of V + Split (§10); its algebras (§9).*
- *[T3] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/free-model-invertibility-r3-2026-12-14.md>: Q4 and C.1 (failure of exterior transport for N_L in degree 5 and for the outer join h in degree 4).*
- *[T4] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/free-model-invertibility-r4-2026-12-14.md>: Q3 (V^tr, V with exterior transport on both sides for every head, is admissible).*
- *[L] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md>: §3–7 (the lax arrow object countermodel; graph classification) and §9 (ObsSplit).*
- *[O] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/observed-split-limits-2026-12-14.md>: Researcher Response 1.*
- *[A] <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/split-ord-lax-limits-all-shapes-2026-12-14.md>: Researcher Response 1, Parts A–C (transfor entry lemma; the reading ord ∨ H; principal-only observations).*

## 1. Setting

**V-algebras.** As in [A] §1: ω-sesquicategories with the operations of the T₁₂ signature (elementary interchangers ι, naturality cells, route cells, the auxiliary operations h, W, H_L, H_R, K, J and shifted joins) satisfying the equations of V, the least admissible theory ([r8]). F_V(Γ) is the free V-algebra on a finite globular pasting diagram Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. π : F_V(Γ) → 𝔉(Γ) is the quotient to the free strict Gray-enriched category. Hom degree: a cell of a hom 𝒦(X, Y) of dimension n has hom degree n (global dimension n + 1).

**Genuine lax limits.** As in [A] §1. For a diagram D in 𝒦 indexed by a finite computad J, with any marking (a set of generators whose cone cells are required invertible), a genuine lax limit L has an isomorphism 𝒦(X, L) ≅ Cone_J(X, D), natural in X, onto the ω-category of lax cones with Gray-shaped transfors, under which the entries of a cell c are its postwhiskerings q_v ▷ c by the legs and its cut-0 principals E(c, λ_α) against the cone cells. A genuine lax cotensor C^W is the genuine lax limit of the constant diagram at C indexed by W.

**Contextual conditions.** A *kill (invert) condition* is a family Z = (Z_Γ), Z_Γ a set of cells of positive hom degree of F_V(Γ) lying in homs (aᵢ, aₙ) into the last object. Its mark holds at an object C of 𝒦 if every algebra map φ : F_V(Γ) → 𝒦 with φ(aₙ) = C sends Z_Γ to identities (strictly invertible cells); operands are saturated as in [A] §1. An *equation condition* is a family 𝒮 = (𝒮_Γ) of parallel pairs with the same landing convention; its mark holds at C if φ equates every pair. A condition is **entry-stable** if it is closed under (i) postwhiskering by a new final 1-generator, Γ ↦ Γ ∨ [1], and (ii) the cut-0 principal E(–, λ) against a new generator λ of any dimension whose target is a new last object.

**Readings of Split** ([A] §1). (I)(C): every contextual Split instance landing in C holds under every φ with φ(aₙ) = C. ord(C): the kill mark of Z^ord, the contextual cells with identity π-image. H(C): every object B with a 1-cell B → C satisfies (I).

**Locality of a predicate.** Call a predicate R on objects *local* if R(C) depends only on the cells with final 0-target C, with all operations of 𝒦 whose output is such a cell (including precomposition by arbitrary cells). More precisely, R is invariant under any bijection between the cells into C in 𝒦 and the cells into C′ in 𝒦′ that commutes with these operations. ord and (I) are local; H is not.

**Cotensor hull.** For a predicate S on objects, S♯(C) holds if S holds at C^W for every finite computad W with any marking, whenever C^W exists.

## 2. What is known

1. **Transfor entry lemma** ([A] Part A). In a genuine lax limit, a cell of positive hom degree whose generating entries are identities (strictly invertible) is an identity (strictly invertible). Genuine limits detect: parallel cells with equal entries are equal.
2. **Entry-stable conditions are limit-closed.** For every entry-stable kill or invert condition, the mark is closed under genuine lax limits over every finite computad with any marking. The same holds for every entry-stable equation condition. (Proof: the entries of φ(c) are images of entry operations applied to c, so they lie in the condition at a vertex; then apply 1.) Instances: cells of hom degree ≥ n + 1 (kill), cells of hom degree ≥ k (invert), Z^ord (kill and invert; [A] A.5).
3. **No entry-stable Split reading below ord** ([A] Part C). There is a saturated ord object C and a contextual Split pair u, v with E₃,₄(u, Z) ▷ p ≠ E₃,₄(v, Z) ▷ p. Hence every entry-stable equation condition containing the Split instances fails at some ord object.
4. (I) is not closed under genuine lax limits, not even the lax arrow object with invertible comparison ([L] §3–7). ObsSplit (postwhiskering and unary cylinders) is implied by ord and closed under graph-indexed limits ([L] §9). ObsSplit⁺ (all cut-0 observations) is not implied by ord ([O]).
5. P = ord ∨ H satisfies ord ⇒ P ⇒ (I), is closed under every genuine lax limit, and holds at non-ord objects (every object of every V + Split algebra). It is the largest reading of the form ord ∪ H′ with H′ ⊆ (I) closed under domains of incoming 1-cells ([A] Part B). It is not local.
6. Exterior transport (p ▷ ℓ(A, …) = ℓ(p ▷ A, …)) fails in V for N_L in degree 5 and for h in degree 4 ([T3]). Above degree 4 the only top-word equations of V are the subdivisions and transports (left, middle, right) of the unary cut-0 heads ([P] §§2, 4); higher principals E_{p,q}, q ≥ 2, have no middle transport. V^tr is admissible ([T4]).
7. Elementary consequences. S♯ ⇒ S (W a point). ord♯ = ord (by 2). (I)♯ is local, ord ⇒ (I)♯ (by 2 and ord ⇒ (I)), and (I)♯ holds at every object of every V + Split algebra with genuine lax limits.
8. Partial argument for (I)♯ under graph-indexed limits. Let L be a genuine lax limit over a finite graph with every vertex in (I)♯, and u, v a Split pair landing in L. The vertex entries are equal by (I) at the vertices. An edge cone cell λ factors as λ̂ ▷ κ through the universal 2-cell κ of D_w^{[1]}. Middle transport of the unary cylinder gives cyl(λ, u) = cyl(κ, λ̂ ▷ u), and λ̂ ▷ u = λ̂ ▷ v by (I) at D_w^{[1]}. So (I) holds at L. What is not shown is (I) at L^W, which (I)♯(L) requires.

## 3. Questions

**Q1 (main: which conditions survive).** Characterize the predicates on objects of V-algebras that are closed under genuine lax limits over every finite computad and every marking, among those defined by a contextual condition (kill, invert or equation). In particular: is a contextual mark closed under all genuine lax limits **if and only if** it equals the mark of an entry-stable condition? If not, describe the additional limit-closed marks, or give one that is not of this form.

**Q2 (main: the cotensor hull).** For every local predicate S on objects of V-algebras, is S♯ closed under genuine lax limits over every finite computad and every marking? If so, is S♯ the largest local predicate contained in S that is closed under genuine lax limits? If not, give the weakest natural hypothesis on S or on 𝒦 under which it holds (for example, middle transport of every cut-0 principal against the universal cones, exterior transport as in V^tr, or commutation of lax cotensors with lax limits, (lim_J D)^W ≅ lim_{J ⊗ W} or lim_{W ⊗ J}), with a countermodel without it.

**Q3 (main: Split).** Is there a local predicate R with ord ⇒ R ⇒ (I), closed under genuine lax limits over every finite computad and every marking, that holds at some non-ord object of some V-algebra with genuine finite lax limits? (I)♯ is the natural candidate (§2.7). Either prove that it qualifies, give another R, or prove that every such R is contained in ord in some V-algebra (which would show that a non-local reading such as P is forced).

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q2 and Q3 for indexing computads of dimension ≤ 2, and the commutation question in Q2 for W the walking arrow.

## 4. What counts as a solution

Proofs at the level of [A] Parts A–B and [L] §9, citing the face recursions and base equations of [P] case by case, or explicit countermodels with every equation of V checked. For Q3, a non-ord example needs an actual V-algebra with the required genuine lax limits, or a proof that one exists.

## 5. Literature

Searched 2026-12-14. Orthogonality and enriched reflective subcategories: Kelly, *Basic Concepts of Enriched Category Theory*, §§3.8, 6.2; Adámek–Rosický, *Locally Presentable and Accessible Categories*, §1.C and Theorem 2.48. Lax limits and the Gray tensor of strict ω-categories: Ara–Maltsiniotis, arXiv 1607.00668 (Appendices A–B). Oriented ∞-categories and lax (co)limits: Gepner–Heine, arXiv 2510.10504; Loubaton, *Categorical theory of (∞, ω)-categories*, arXiv 2406.05425 (Gray tensor, lax (co)limits and their weighted forms). None of these treats directed interchange with laws imposed at some objects, or local predicates that are not orthogonality classes, beyond [S], [L], [O], [A].

# Researcher Response 1

## Local marks and genuine lax limits: results and remaining existence problem

**Date:** 2026-12-14.  
**Input:** `local-marks-lax-limits.md`.

### Status and exact answers

This report does **not** claim a full resolution. It answers Q1 negatively, answers Q2 negatively with an exact replacement criterion and a sufficient closure theorem, and proves a local limit-closed Split predicate. The nonordinary **complete** model required by Q3 remains unconstructed. A general nonconstant tensor-flattening theorem in the original V setting also remains unproved.

| Question | Established result | Location |
|---|---|---|
| Q1: does genuine-limit closure characterize entry-stable presentations? | **No.** Structural strict interchange in every incoming hom is a contextual equation mark preserved by genuine lax limits, but it has no entry-stable kill, invert, or equation presentation. | Part A |
| Q2: is every local predicate's cotensor hull limit-closed? | **No.** A four-element Boolean lattice gives a counterexample at a binary product. All proposed transport and cotensor commutation hypotheses hold there. | Part B.1–B.2 |
| Q2: does locality pass to arbitrary cotensor hulls? | **No.** The empty cotensor gives a separate counterexample. This does not refute the special claim about `(I)^sharp`. | Part B.3 |
| Q2: replacement results | An exact local-type criterion, a finite-product/subobject sufficient hypothesis, and the valid maximality implication. | Part B.4–B.6 |
| Q3: local predicate between ord and Split, preserved by limits | **Yes for these three properties.** `ord => ParObsSplit => (I)^sharp => (I)`, and ParObsSplit is local and closed under every specified genuine finite lax limit. | Part C.1–C.5 |
| Q3: nonordinary example with all genuine finite lax limits | **Not established.** An explicit F_2 model has genuine arrow objects; a proved obstruction prevents a completion preserving its old arrow universal property. | Part C.6–C.8 |
| Q4 | Q2 is already false in dimension zero. Pointwise commutation with the walking-arrow cotensor fails for a graph-indexed limit. The Q3 complete-model requirement remains open. | Parts B and D |
| Correct tensor order | The constant-diagram law uses `W tensor J` in the convention here. General nonconstant flattening in arbitrary V remains unproved. | Part D |

All claims about V are relative to the presentation and established background in the submitted file. Sources are listed at the end. New all-degree claims are paper proofs. The Python programs check explicitly stated finite arithmetic; they are not proof-assistant formalizations of V.

### Conventions that affect the conclusions

**Structural strict interchange** equates the two structural composites forming the boundary of a designated interchanger. It does not declare that designated higher cell to be an identity. The designated cell can be a nonidentity endomorphism when the incoming hom's structural compositions are strict. Part A uses this distinction.

Part A does not interpret the phrase “omega-category of cones” as automatically imposing strict interchange in every situation. Its proof assumes that the receiving homs are structurally strict, then derives strict interchange for the stipulated standard Gray transfor compositions by gluing their prisms.

Contextual equation conditions in the question use pairs already parallel in their free arity. Applying a principal to such a pair need not produce another parallel pair: [A], C.7, separates identities on different bases. Literal unconditional entry closure must therefore either reject such a generating pair or enlarge the test syntax to permit equal-dimensional terms with different faces. Part A's separation works under either interpretation. Part C uses an explicit **actual-parallelism premise**. It is a conditional equation condition, not an unconditional equation family of Q1.

The semantic criterion in Part A.7 requires a test language closed under observations. Kill and invert tests qualify as written. For equations, use the enlarged unconditional equality-test language or first fix a precise admissible observation syntax. An observation cannot silently be discarded because its values have different faces.


### Part A. Q1: a contextual mark beyond entry-stable presentations

#### 1. The predicate

Let SI(C) mean that, for every X, the structural compositions of K(X,C) satisfy strict interchange in every pair of dimensions. Equivalently impose, for every contextual elementary interchanger at a positive global cut,

    s iota_k(F,G) = t iota_k(F,G), for k >= 1,

including the placed rectangular versions. These are parallel pairs in the stated free arities, so SI is a contextual equation mark. SI does not set the distinguished interchanger itself to an identity. The associative, unital, functorial fixed actions already belong to the underlying sesquicategorical structure. Adding these structural interchange equations makes each incoming hom a strict omega-category.

SI is not the universal mark. On Gamma = Sigma(G^2 vee G^2), the two global-three histories in the boundary of the adjacent global-four inner square differ by the order of the two generating global-three advances. This one-outer-interval arity has no proper cut-zero global-three crossing; hence its global-three equations cannot exchange these advances. The target of F_V(Gamma) is not SI.

#### 2. Closure proof

Suppose every vertex of a genuine lax limit is SI. Fix X. Each receiving hom K(X,D_v) is then a strict omega-category. Consider four composable n-transfors in an interchange rectangle at cuts i<j<n. Let T be the free strict omega-category obtained by gluing their four n-globes along the specified common boundary grid. At an indexing k-generator, each individual transfor supplies the actual Gray prism map from its n-globe tensor the k-globe into the receiving hom. Their restrictions agree on the gluing faces by the transfor boundary recursion, inductively over the faces of the indexing generator. Fixed diagram faces use the prescribed structural actions into that same receiving hom.

The Gray tensor preserves the colimit gluing the globes (the biclosedness property used in [A, A.3]). Therefore the actual prism maps glue to a strict functor T tensor G^k -> K(X,D_v). This constructs the evaluation; it does not assume an arbitrary boundary assignment extends across a quotient. The two composites in T agree by strict structural interchange, so their tensor prisms and their evaluations agree. Standard transfor composition is precisely evaluation of these composite prisms. Thus the two composite transfors have equal entries at every generator and vertex. Entry detection gives structural interchange at the apex. For the empty diagram the incoming hom is terminal. No named V operation is transported across an exterior whiskering in this proof.

#### 3. Exclusion of pure kill and invert marks

##### Positive strictification lemma

For a finite pasting arity Gamma, form the free V-algebra with the structural SI equations at every target, denoted F_{V+SI}(Gamma). The canonical map F_V(Gamma) -> F_{V+SI}(Gamma) reflects identities, and every original nonidentity positive-dimensional cell has a noninvertible image.

Proof. Build the free layers as in [P, sections 1-3], adding strict structural interchange to the structural word equations. Retain the positive charges m_d of [P]. Every newly imposed SI equation exchanges two orders of the same structural inputs. Additivity and invariance under fixed actions give equal charges on its two sides. In particular these equations cannot identify a positive word with an identity. Through degree three the added equations permute independent atomic advances, preserving the event count and the positional moment used in the degree-four formula. The two-skeleton is unchanged, so the original low nonempty-face assertion and finite bound on three-histories still apply.

Proceed by dimension. A previous proper operand cannot become a unit, by the lower-dimensional identity-reflection induction. Thus an original proper head retains its proper branch and positive charge. New composable words are allowed after lower SI identifications; their charges are sums of their head charges. The constructor face checks of [P, section 3] are identities in the lower charges and remain valid on these words. This is the provisional-table induction used in [S, sections 4-5]; it does not require distinct input layers or prohibit powers of a newly created loop. All unconditional V equations preserve the charges. Every proper guarded test still has positive charge, so a successful test has a declared unit specialization and its equation already holds. Consequently the provisional tables satisfy every V equation.

If an original cell has positive charge, so does its image. A strict inverse would give a sum of nonnegative charges equal to zero with one summand positive.

For the low moment, first expand a degree-three outer crossing into its atomic adjacent swaps, as in [P, section 3]. A degree-three structural interchange swaps histories on disjoint intervals. An atomic advance or swap in one interval leaves the active-slot positions of an event in the other interval unchanged; events on the other interval preserve interval length. Both orders consequently have the same multiset of atomic events with the same before/after slot counts. Hence both the event count and the sum J_0 agree termwise. The two-skeleton and degree-three typing are unchanged, so the original bounds m<=M and |J_0|<=g m remain valid. The Gray tableau is already unchanged by SI, so its cochain correction to m_4 agrees as well.

For the new composability issue, the construction is a rank-by-rank free term construction, not a quotient of only the old set of cells. At each rank include every word whose faces match in the already constructed lower quotient. New composability first arises in global degree four. The charge of each new word is its additive sum. Above degree four the head-charge formulas use only the lower charges, fixed edge lengths, and normalized unit branches. The face-conservation proof in [P, section 3], including the same-hemisphere induction, is a sequence of polynomial equalities in these data. Its lower conservation hypotheses have already been established at the preceding rank. Thus it applies to every newly typable word, including loops and powers, exactly as the arbitrary-loop argument in [S, section 4].

The complete guard inventory remains valid. The shifted-join and seed-factorization guards are nonempty pastes containing an inner comparison whenever proper. The mixed-paste and auxiliary-lift guards, the basic-whiskering guards, and the triple/vertex guards are the specified inner positional comparisons with fixed actions. A proper such comparison has positive charge; fixed actions retain that charge. A successful guard therefore has a unit specialization. Its conclusion is the prescribed same earlier seed, unary word, or identity, as in [P, section 2]. Structural SI makes the boundaries of an inner comparison equal; it does not make its positive head an identity. This is precisely why no additional proper guard becomes active.

A pure kill condition true at all SI targets has only V-identity tests: evaluate a selected free cell at the last target of F_{V+SI}(Gamma). The same reasoning applies to pure invert conditions. Such marks would be universal, so neither can define nontrivial SI.

#### 4. An auxiliary detector for equation tests

Let A_0=F_V(Gamma), and let t != u be parallel positive-hom-degree cells in A_0(0,B), with B last. Restrict Gamma to the interval starting at their source if necessary. A term on this interval cannot use a generator strictly preceding its initial zero-cell. Map preceding vertices to that initial vertex and their generators to the appropriate identities; the selected terms remain unchanged, so the eventual model also interprets the original arity. Then no nonidentity global one-cell enters 0. For hom degree zero or one the free strict Gray quotient distinguishes the pair, because positive-cut identities first alter global degree three. Appending a final one-generator and taking the free strict Gray category gives an SI target distinguishing their postwhiskerings.

For hom degree p >= 2, choose q >= 4 and append a right q-globe Z:B -> D. Put A=F_V(Gamma vee Sigma G^q). In the last raising step constructing E_{p,q}(x,Z), take the last interior bridge, immediately below the principal. Its global output dimension is r=p+q, and the principal has global dimension r+1. For p=2,3 this is the right-raising declaration. For p>3 it is the final left-raising declaration. In either case the bridge retains the entire actual left input x: either its output index exceeds the retained fixed argument's degree, or x is the actual moving argument. The hemisphere restriction in [P, section 1] does not replace x by a face.

Define F(x)=0 for identities; F(u)=2 if u is not an identity; F(x)=1 for every other nonidentity. Thus F(t) != F(u). Normalize unit branches first. Give both signs of the selected proper final-interior-bridge declaration on (x,Z) the tag F(x), and give every other proper global-r head tag zero. Extend n additively to collected words and preserve it under fixed lower actions.

The free-layer theorem [P, sections 2 and 4] makes n well defined. At this output degree, proper unguarded top replacements are subdivisions and transports of cut-zero unaries. They do not change a proper auxiliary head. Lower-field equalities preserve x. Proper mixed-pair guards in the free algebra are inactive; successful tests are unit specializations, normalized before assigning tags.

The signed raising recurrence gives

    n(s E_{p,q}(x,Z)) = n(t E_{p,q}(x,Z)) = F(x).

Each immediate principal face uses exactly one selected last interior bridge. Its preceding principal has a different head tag and therefore tag zero; all other contexts have lower dimension. Orientation swaps the routes but does not change their tags.

#### 5. Strict target for the auxiliary detector

Append v:D -> C, and let Q be the free strict Gray category on this extended diagram. Retain A on old targets. Every new incoming hom has its Q value, with an additional coordinate only on the full span 0 -> C.

The additional coordinate is a strict omega-category in hom degrees r-1 and r:

* below degree r-1 there is one cell;
* degree r-1 cells are nonnegative integers a;
* degree r cells are pairs (a,b), one cell from a to b;
* above degree r there are only iterated identities.

At degree r-1, structural composition is addition. At degree r, top composition is (a,b);(b,c)=(a,c), the identity at a is (a,a), and every lower composition is componentwise addition. Strict interchange follows from commutativity and associativity of addition. Other homs have the zero-coordinate subcategory. Thus every incoming hom at C is strict.

Postwhiskering an old global-r cell a by v gives (pi(a),n(a)). Through global degree r-1 it has its strict Gray value. In degree r+1 its additional coordinate is the unique pair on its two tagged faces, and above that the forced identity coordinate. This works even when old (r+1)-cells have faces with different tags. Unlike [A, Part C], no conservation of n across old (r+1)-cells is needed.

The action preserves structural compositions by the additivity and fixed-action invariance of n. A tagged auxiliary has full span 0 -> D; it cannot be introduced by a structural paste from two proper shorter spans. This checks associativity across intermediate old targets. No nonidentity span enters 0 or leaves C.

##### V operations and equations

Normalize declared unit branches first. Every proper new target head of global output at most r has its strict Gray value and tag zero. In output r+1 use the unique additional-coordinate filler on the already defined boundary. Above it the coordinate is forced by globularity.

The equation audit is dimension-separated:

1. Structural equations follow from the composition formulas and additivity of the old tag.
2. Below output r, every value has its strict Gray coordinate.
3. At output r, transported old equations hold because n is well defined. Every proper new target principal, unary, and auxiliary has zero tag. Thus the shifted-join, seed-factorization, mixed-principal, basic-unary-whiskering, and triple/vertex conclusions have equal zero tags unless they are old equations under an exterior context; those were already checked. Unit instances retain the same actual specialized value on both sides.
4. A transported selected old auxiliary is not an intrinsic new auxiliary. Its original bare proper mixed-pair guard is tested in the old algebra and fails there. Closure of an established equation under an exterior context does not replace that premise by identity of the transported comparison. There is no unconditional exterior transport for the tagged auxiliary in [P].
5. At output r+1 and above every pair of parallel additional-coordinate cells is equal. The Q coordinates satisfy their strict Gray equation. Hence every actually parallel V equation holds, including newly successful guards.
6. New nonzero tags exist only on 0 -> C. Such cells cannot be proper cut-zero operands. Their positive-cut operations are supplied by the strict additional-coordinate category. This covers arbitrary new assignments.

The old principal transported by v has coordinate (F(x),F(x)), while a proper intrinsic new principal on the transported right argument has (0,0). For proper x these cells are not parallel. Thus the explicit principal vertex-transport schema's actual-parallelism premise fails. All upper equations between parallel cells remain valid.

The two observed cells E_{p,q}(t,Z) v and E_{p,q}(u,Z) v have coordinates (F(t),F(t)) and (F(u),F(u)), so they are unequal at the SI target C.

The unit-normalization check at the critical rank is as follows. Square, unary, and principal unit branches are identities on lower-rank bases, so have tag zero. The h and H_L branches retain fresh unary heads, also tagged zero. K, J, G, and H retain fresh earlier seeds or principals, or their structural pastes; none calls the selected last interior raising-bridge declaration. A raising bridge with a unit moving variation is an identity. A unit fixed input invokes the construction on its face through the surviving fresh principal and then iterated identities. A specialization may retain an earlier fresh bridge, but it remains intrinsic at C and receives zero tag. Each recursion either lowers the declaration or reaches a previously checked seed. Every stored operand has rank strictly below r, so a tagged rank-r cell cannot itself be retained as an operand. A surviving rank-r head still ends at C and is a fresh head; it is not the old auxiliary followed by v. A pure terminal-vertex branch acts on a lower-rank argument and its rank-r identity has tag zero. Old unit cases were normalized before n was defined.

#### 6. Consequence

An entry-stable equation family defining SI must fail at the non-SI free target of section 1. Choose one failed test and its assignment. The auxiliary detector gives a strict target where an iterated entry observation of that test fails, contradicting entry stability and equivalence to SI. If only syntactically parallel pairs are admitted, the detector may show the observed pair is not parallel even before evaluation; then literal closure is impossible already.

Together with the positive strictification lemma, SI is a contextual equation mark preserved by genuine finite lax limits but admitting no entry-stable presentation of any of the three types.

#### 7. Unconditional semantic criterion

Fix a test type. For a class M of targets, let Th(M) be all tests true throughout M, and let Obs(t) be all finite entry observations, including t. Put

    Safe(M) = {t | Obs(t) is a subset of Th(M)}.

Safe(M) is the largest entry-stable subset of Th(M). Therefore ES(M)=Mod(Safe(M)) is the least entry-stable-definable superclass of M. If A is entry stable and M satisfies A, then A is a subset of Safe(M), so ES(M) is a subclass of Mod(A). Conversely every member of M satisfies Safe(M). Consequently M has an entry-stable presentation exactly when M=ES(M). For M=Mod(T), this is equivalently Safe(M) entails T.

This result does not assume that semantic consequence preserves entry stability. Given known entry-stable sufficiency, the genuine finite-lax-limit closure of M is contained in ES(M). The reverse inclusion would require an additional realization theorem.



### Part B. Q2: countermodels and replacement theorems

These notes address Q2 of `upload/local-marks-lax-limits.md`. The two finite countermodels below also apply when every indexing computad has dimension at most two; the first failure uses a discrete two-vertex computad.

#### 1. Every finite meet semilattice with a greatest element is a suitable V-algebra

Let P be a finite poset with finite meets, including a greatest element 1. Regard P as an ordinary category: there is exactly one arrow x to y when x <= y, and no such arrow otherwise. Regard this category as an omega-category by adjoining only iterated identity cells above dimension one.

This determines a V-algebra. Every head of the T12 signature with positive hom degree has exactly one possible value for any admissible list of inputs: the iterated identity of the appropriate dimension. Any two parallel one-cells are equal, and there are no nonidentity cells above global dimension one. Consequently the boundary of each constructor is well typed. Every structural equation, every base equation (7)-(18), every unary subdivision and transport, every auxiliary-head equation, and every successful guarded equation of V has the same unique value on both sides. This argument checks the entire infinite family of V equations at once; it does not merely check a truncation. In fact the same argument checks all exterior and middle transport equations proposed in Q2.

For a diagram D indexed by any finite computad J, with any marking, put

    L = meet { D(v) : v is a vertex of J }.

The empty meet is 1. For an apex x, a lax cone exists precisely when x <= D(v) for every vertex v. If it exists, every leg is the unique available arrow and every comparison cell is an identity. Every higher coherence is an identity. Every marking is satisfied. Therefore Cone_J(x,D) is either empty or the terminal omega-category. It is terminal exactly when P(x,L) is terminal. This gives the required genuine isomorphism P(x,L) = Cone_J(x,D), natural in x, and its entries are precisely the specified postwhiskerings and principals (which are identities). Thus all the required genuine finite lax limits exist.

For a finite marked computad W,

    C^W = C     if W has at least one vertex,
    C^W = 1     if W has no vertices.

A nonempty computad necessarily has a vertex. Thus this exhausts all shapes and all markings.

#### 2. A counterexample to cotensor-hull limit closure

Take P to be the four-element Boolean lattice, ordered by inclusion:

    0 = empty set,
    a = {0},
    b = {1},
    1 = {0,1}.

Define a predicate on all V-algebras by

    S(C) iff there exists a nonidentity one-cell with final target C.

This is local in the stated sense: it refers only to the one-cells into C and the distinguished identity one-cell of C. The incoming-one-cell counts in P are respectively 1, 2, 2, 4. Hence

    S(0) is false;
    S(a), S(b), S(1) are true.

Since 1 satisfies S and every nonempty cotensor of C is C, S-sharp = S on this algebra. Both a and b satisfy S-sharp, but their genuine product is

    a meet b = 0,

which does not satisfy S-sharp. This disproves Q2 before any positive-dimensional indexing generator is introduced.

The failure persists with every middle and exterior transport identity, since those hold in this V-algebra. It also persists with cotensor/limit commutation. Directly, for every finite diagram D and every W,

    (meet_v D(v))^W = meet_v (D(v)^W).

Both sides are the original meet when W is nonempty and are 1 when W is empty. The same calculation gives the proposed tensor-shape formula whenever the tensor has vertex set J_0 x W_0: the meet indexed by that product is the original meet if W is nonempty, and 1 otherwise. In particular the walking-arrow cotensor is literally the identity and commutes with every genuine lax limit here. Thus none of the ambient transport or commutation hypotheses listed in Q2, by itself, can repair the universal assertion for arbitrary local S. Closure under powers imposes no closure under products of different targets.

#### 3. An independent failure of locality of an arbitrary cotensor hull

Let K be the chain 0 < c and let K' be the chain 0 < c < t. Both are V-algebras with all genuine finite lax limits by Section 1. Define the local predicate

    S(C) iff exactly two one-cells have final target C.

The entire incoming structure at c is identical in K and K': it has the arrows 0 to c and the identity of c, their iterated identities, and exactly the same precomposition operations. No arrow with source t can contribute to an operation with final target c.

In K, c is terminal, so every cotensor c^W is c, including the empty cotensor. Thus S-sharp(c) holds. In K', the empty cotensor of c is t, which has three incoming one-cells. Thus S-sharp(c) fails in K'. The two local incoming structures at c are identical, but the hull differs. Accordingly, a general assertion that S-sharp is local whenever S is local is false even when all finite cotensors exist. This does not refute the special locality assertion for (I)-sharp: every terminal target satisfies (I), so this particular obstruction is absent for (I).

#### 4. The valid maximality implication

For any predicates R and S, if R is closed under all the genuine finite lax limits under consideration and R implies S, then R implies S-sharp. Indeed, for each C satisfying R, every existing C^W is a genuine limit of a constant diagram of R targets, so R(C^W), and hence S(C^W), holds.

Consequently:

> If S-sharp is local and is closed under the required genuine lax limits, it is automatically the largest local predicate contained in S with that closure property.

The maximality proof requires no transport or tensor formula. The unresolved assumptions in any application are the locality and limit closure of the candidate hull, not maximality.

#### 5. An exact ambient criterion for the universal assertion

Work in a fixed V-algebra K with the specified limits and cotensors. Write tau(C) for the isomorphism type of the local incoming structure of C, and put

    T(C) = { tau(C^W) : W is finite and C^W exists }.

For a nonempty diagram D with genuine limit L, the following statements are equivalent:

1. For every local S, all S-sharp(D(v)) imply S-sharp(L).
2. T(L) is a subset of the union over vertices v of T(D(v)).

For sufficiency, S holds at every local type in the union, hence at every type in T(L). For necessity, take S to be membership in that union of local types. This is a local predicate by construction. It marks the cotensors of all vertices; failure of the inclusion exhibits a cotensor of L that it does not mark.

For an empty diagram, no such universal implication can hold for all local S, since one can take S to be false. If only predicates true at terminal targets are considered, add the terminal local type to the union; the same proof applies. This criterion is an exact weakest ambient condition for the stated quantification over all local predicates. It is much stronger than transport or Fubini. The Boolean-lattice example violates it because the local type of 0 is neither an atom's type nor the terminal target's type.

Within the special class of finite meet-semilattice V-algebras, there is also an exact simple criterion on S: S-sharp is closed under all finite lax limits if and only if S(1) holds and the S-marked elements are closed under binary meets. The necessity includes the empty limit; the sufficiency follows since every finite lax limit is the meet of its vertices. This makes the missing product condition explicit.

#### 6. A natural sufficient condition on S in a general genuine-limit setting

Assume the ambient V-algebra has all genuine finite lax limits. In particular it has finite products and unmarked cotensors by every finite globe. Assume S is preserved under finite products, including the empty product, and under subobjects in the underlying ordinary category. Then S-sharp is closed under every genuine finite lax limit.

Here is the required finite-classifier argument. For each n, choose an oriented walking n-globe G_n matching the lax convention. The cotensor C^{G_n} represents the set of hom n-cells into C:

    K_0(X, C^{G_n}) = cells_n(K(X,C)).

For n = 0 this is the one-point cotensor. Inductively, a cone over a constant diagram on G_n consists of the two parallel (n-1)-cells specified by its hemispheres and one n-cell between them. The diagram's nonidentity generators all map to identities in the constant diagram, so its additional identity whiskers reduce by the structural unit equations and the declared unit values in [P]. If a choice of lax direction reverses the top orientation, use the oppositely oriented globe; it is still among the allowed finite computads.

Let L be the genuine limit of D and let W be finite. A map X to L^W is uniquely specified by the generating cells of its W-cone, with their globular boundaries. Each such n-cell into L is, by the genuine J-cone isomorphism, uniquely specified by finitely many generating entries into the targets D(v), together with their lower faces. There are finitely many entries because J and W each have finitely many generators and finite dimensions. To distinguish arbitrary cells, include the full globular boundary data; parallel-cell detection alone is not enough.

All these entry functions are natural in X: this is part of the stipulated natural genuine universal isomorphisms, and precomposition acts on the cone data entry by entry. Each entry of hom degree n is therefore classified by a map into D(v)^{G_n}. Taking their finite product gives a map

    L^W --> product_i D(v_i)^{G_{n_i}}

whose induced function on maps from every X is injective. Thus this map is a monomorphism in the underlying ordinary category. Empty products cover the empty J or W cases.

If every D(v) satisfies S-sharp, then every factor D(v_i)^{G_{n_i}} satisfies S. The finite product satisfies S, and subobject closure gives S(L^W). This holds for every W, so L satisfies S-sharp. No commutation of cotensors with nonconstant limits is used.

This is a substantive sufficient condition, not a claim that product/subobject closure is necessary. The exact criterion in Section 5 describes the weakest ambient condition for all local S. If one additionally proves that S-sharp is local in the application, Section 4 supplies its maximality among local limit-closed subpredicates of S.

#### 7. Runnable evidence

Run `python3 q2_verify.py`. The program verifies the poset-category operations, 1,364 universal-property truth-table instances and 1,705 cotensor-commutation instances for the four-element countermodel, as well as the equality of the two precomposition tables in the locality counterexample. Its output explicitly separates those finite checks from the all-dimensional thinness proof in Section 1.

The claim that every V equation is satisfied rests on that all-dimensional proof, not on a finite enumeration of the schema table.


### Part C. Q3: conditional Split observations

#### Status

There is a local predicate satisfying `ord => R => (I)` and closed under all the genuine finite lax limits in the question. A nonordinary example with a genuine arrow object can also be given. I have not proved existence of a nonordinary example in an algebra with **all** genuine finite lax limits. Consequently this is not a complete answer to Q3 as asked.

#### 1. Definition

For a contextual Split pair `(u,v)`, allow finite words of these operations, with the same auxiliary operands and placements on both sides:

1. exterior postwhiskering by a one-cell;
2. a cut-zero principal with the preceding value as its moving argument.

The word of length zero is allowed. Both displayed evaluations must be defined; their resulting cells have the same dimension, but need not be parallel. No auxiliary head is allowed as an extra observation operation. Auxiliary heads can still appear in the defining faces of a principal.

Write `ParObsSplit(C)` when, for every such contextual pair and observation word whose values `a,b` end at C,

    s(a) = s(b) and t(a) = t(b)  implies  a = b.

This implication uses equality of the actual immediate faces in the algebra. It does not use equality of quotient images, and it does not infer that all observed pairs are parallel.

All operands are saturated, in the sense specified in the question.

#### 2. The two implications and locality

Each original Split side has identity image in the free Gray quotient. The two permitted observation operations preserve this property; this is the principal tensor rule used in [A], A.5, and the postwhiskering part of entry-stability of Z^ord. Therefore, at an ordinary target, both observed values are identities. If they are parallel, their sources agree, and two identities on that same source are equal. This proves `ord => ParObsSplit`.

Original Split pairs are parallel. Taking the empty observation word proves `ParObsSplit => (I)`.

The definition uses only final-target cells, their source and target maps, equality, and the operations with that final target, including the permitted preceding contexts. These are precisely the data under the locality convention in the problem. Any operation-preserving bijection of such incoming data preserves the implication above. Thus the predicate is local under that convention.

Every object of a V + Split algebra satisfies this predicate: the original pair is equal before observation, and applying the same defined operation to equal arguments preserves equality. The actual-parallelism premise is unnecessary in this special case.

#### 3. The boundary lemma for genuine cone transfors

Let z,z' be parallel n-transfors, n > 0, over one computad J. Suppose their generating entries agree on the (k-1)-skeleton. Then the entries z_alpha,z'_alpha at a k-generator alpha are parallel.

Proof. The boundary of a top generator in the Gray globe product D_n tensor D_k is generated by two kinds of proper faces: a proper face of D_n tensor D_k, and D_n tensor a proper face of D_k. The first kind has equal evaluations because z,z' have the same immediate source and target, hence the same iterated faces. The second kind has equal evaluations because the lower-dimensional indexing entries agree. Entries at composites in the attaching boundary are the prescribed structural pastes of these equal generating entries. Hence the full actual source pastes agree, and the full actual target pastes agree.

The tensor differential records the same separation:

    boundary(a tensor b) = boundary(a) tensor b + (-1)^n a tensor boundary(b).

The signs choose hemispheres; they do not affect the equality argument. This is the equality version of the skeleton induction in [A], A.2. It applies to arbitrary attaching maps, including repeated faces and cycles: only the finite skeleton filtration and substitution into the attaching boundaries are used.

For clarity about [P], this is a lemma about the **standard Gray-shaped transfor boundary**, as required by the definition of a genuine limit. It is not an assertion that an arbitrary V principal on unrelated inputs has this boundary after its auxiliary heads are discarded. For E_11 the two pastes are the displayed square faces. Unary raising inserts the varying cell into the two previous pastes, with right variation reversing their order. In the E_22, E_32, E_23 and E_33 seeds, the full displayed source and target pastes of a genuine entry have the corresponding standard transfor boundary values, because the cone isomorphism preserves its source and target. No individual auxiliary is canceled from a composite and no individual auxiliary is claimed to equal a strict atomic paste. In the general raising recurrence, D_i^epsilon = C_a^i[r_a^epsilon(x^i)] and the two updates C_{a+1}^i[z] = C_a^i[z] b_a^+, C_{a+1}^j[z] = b_a^- C_a^j[z] specify those full boundary pastes. Their standard transfor values depend on the already equal proper-boundary data. This uses the compatibility of principal observations with the specified cone isomorphism; it adds no all-head exterior transport identity to V.

#### 4. Closure under genuine limits

Let L be a genuine limit of D and assume ParObsSplit(D_v) for every vertex v. Consider an observed Split pair a,b ending at L and assume it is actually parallel.

At a vertex v its two entries q_v postwhisker a and q_v postwhisker b are parallel by structural functoriality. They are permitted observed Split pairs, obtained by appending a postwhiskering. ParObsSplit(D_v) equates them.

Induct on the dimensions of indexing generators. At a k-generator alpha, the two entries are the prescribed principals E(a,lambda_alpha), E(b,lambda_alpha). Appending that principal is an allowed observation. The boundary lemma makes the entries actually parallel, because the lower-dimensional generating entries have already been equated. ParObsSplit at the receiving vertex equates them.

Thus all generating entries agree. The genuine cone isomorphism detects equality, so a=b. For an empty indexing computad the incoming homs at the apex are terminal and the conclusion is immediate. Marking only restricts allowed cones and does not change this entry argument.

Consequently ParObsSplit is local and closed under all the stated genuine finite lax limits, and `ord => ParObsSplit => (I)`.

Taking constant diagrams gives `ParObsSplit => (I)^sharp` and `(ParObsSplit)^sharp = ParObsSplit`; the reverse implication in the latter equality uses the one-point weight. In particular the candidate supplies a local limit-closed subpredicate of `(I)^sharp` without proving that the entire cotensor hull is limit-closed.

#### 5. Why the earlier obstruction does not refute this predicate

[A], C.7, explicitly identifies its separating values as identities on different seven-cells. They are not parallel. That counterexample refutes the unconditional principal-observation equation family; it does not satisfy the premise in the definition above.

This predicate is a conditional equation family. It is not being presented as a contextual equation condition of Q1, which permits only unconditionally required equations between pairs parallel in their free contextual algebra.

#### 6. A concrete nonordinary example with genuine arrow limits

Modify [L], Sections 2-4, as follows. Replace Z by F_2 in the chain complexes M and P, retain d_5=1 and d_4=0, and replace c(a,b)=ab(a+b) by c(a,b)=ab. Use either the walking arrow or the two-object indiscrete groupoid for J, exactly as in [L].

The hom chain complexes and the underlying evaluation category remain those of [L], now over F_2. Its genuine arrow-object isomorphisms remain valid: the chain formulas use only addition, differentials, and integer signs, all of which descend modulo 2.

The changed global-four inner square in A = G(P) is

    iota_4(a,b) = (0,0,ab).

It has the required loop boundary because d_3(0,0,ab)=0. It has the required unit branches. Constant endomorphisms of J kill the edge coordinate. Reversal acts as negation on the edge coordinate; over F_2 negation is the identity, so reversal preserves this square. Thus the exterior transport calculation of [L], 4.1-4.2, is still valid.

Define positive-cut degree-five operations by their actual prescribed boundary and strict endpoint values, as in [L]. Relative uniqueness follows from k=s-r-t. Define degree-six and higher operations by the unique filler of their prescribed parallel boundary. The proof of uniqueness uses ker(d_4)=im(d_5) and injectivity of d_5, which remain true over F_2.

All V equation-family checks from [L], 4.2-4.6, apply without change: the relevant outer-three crossings are units, outer unary evaluations are additive, degree-five equality follows from the endpoint check at a fixed actual boundary, and higher parallel equations are forced by uniqueness. The replacement polynomial is used only in the correct boundary, unit, and exterior-action checks just supplied.

All Split equations additionally hold. At output degree four this is the pair of identities

    (a_1+a_2)b = a_1b+a_2b,
    a(b_1+b_2) = ab_1+ab_2.

Their prescribed whiskerings have unchanged active coordinates. At output degree five, both sides of an inner split have the same actual boundary and the same two strict endpoint values; relative uniqueness makes them equal. At degree six and above, every pair of parallel cells is equal. All other homs retain strict inner operations. Contextual whiskering preserves the established equality. Thus this is an algebra of V + Split, so every object satisfies ParObsSplit. Every object also satisfies `(I)^sharp`: every existing cotensor is another object of that same globally Split algebra.

It is nonordinary: in K(X,L), a=b=1 gives iota_4(1,1)=(0,0,1), which differs from the identity (0,0,0), while its universal Gray image is an identity. The genuine arrow cone, and its marked version for the indiscrete groupoid, are the same ones proved in [L], 3.

This construction proves neither the existence of all finite genuine lax limits in this three-object algebra nor the existence of a conservative completion adding them. It cannot be used to claim the final requirement in Q3.

#### 7. Remaining requirement

A complete positive resolution needs a V-algebra with all genuine finite lax limits, a nonordinary target satisfying ParObsSplit, and an actual construction or theorem verifying both. A free V + Split algebra supplies nonordinary targets but not limits. The preceding three-object F_2 algebra supplies actual arrow limits but not every finite shape. A generic 'free completion under lax limits' has not been proved conservative for this V signature, and a presheaf completion in strict Gray-enriched categories cannot simply be substituted: it changes the inner-interchanger structure.

The proposed negative alternative in the question also needs a stronger quantifier to negate the positive request. Saying that every candidate R agrees with ord in some algebra is compatible with R being strictly weaker elsewhere; an algebra consisting only of ordinary targets already has that property.

#### 8. The finite example has no full conservative two-edge cotensor extension

There is a stronger reason not to claim completion of the example in §6. It cannot be embedded as a full V-subalgebra into an extension admitting the cotensor of C by the two-edge path `0 -> 1 -> 2` while retaining the old genuine arrow object L. Here 'full' means that the actual homs on X,C,L, their operations, and the old arrow universal property remain as specified in [L].

Suppose T is that two-edge cotensor. Write lambda_01,lambda_12 for its universal comparisons. The universal property of L supplies three maps T -> L: restrictions r_01,r_12 to the individual edges, and concatenation m classified by lambda_01;lambda_12. Let r_02=m.

At testing object X, the degree-two hom cells of K(X,T) with the degenerate boundary in question are independent pairs `(a_1,a_2)` in F_2^2. Their vertex entries are zero, and their two edge entries are a_1,a_2 in Q_3. This follows directly from the standard transfor-entry description: Q has only its one cell through hom degree two, so all the relevant boundary equations are trivial.

The action of the classifying one-maps on higher cells uses a specific existing equation. For any positive-dimensional c and an edge classifier r with kappa postwhisker r = lambda, middle transport of the cut-zero unary gives

    E_{n,1}(r postwhisker c, kappa)
      = E_{n,1}(c, kappa postwhisker r)
      = E_{n,1}(c, lambda).

These are the unary extensions of [P]'s equation (8). Thus the two restrictions select a_1,a_2. This inference uses unary middle transport, not ordinary naturality in the source variable alone.

Apply the same equation to the concatenation classifier m, followed by the cut-zero stationary subdivision law for E_21. It expresses the composite-edge observation as the paste of the two edge observations, and in Q that paste is addition. Consequently m takes `(a_1,a_2)` to `a_1+a_2`. All lower fixed contexts here are identities.

Take two such degree-two hom cells a,b. Degree-four exterior one-transport for the inner square, [P]'s low equation (9), implies

    r_01 iota_4(a,b) = iota_4(r_01 a,r_01 b),
    r_12 iota_4(a,b) = iota_4(r_12 a,r_12 b).

The vertex entries of this square are zero. Its two edge entries are therefore `a_1 b_1` and `a_2 b_2`, by unary middle transport along the two restrictions. Unary middle transport along m, followed by the stationary subdivision for E_31, says that the edge entry after concatenation is their sum. Applying exterior transport instead along m says it is `(a_1+a_2)(b_1+b_2)`. Hence existence of T would force

    a_1 b_1 + a_2 b_2 = (a_1+a_2)(b_1+b_2)

for every quadruple. For `a=(1,0)` and `b=(0,1)` the sides are 0 and 1, respectively. This is a contradiction.

Only V's established degree-four exterior transport and unary stationary subdivisions are used; Split at T is not assumed. Thus even a full completion preserving the specified genuine arrow object is impossible for this example. This proves an actual obstruction to the tempting completion argument. It does not prove that all nonordinary complete V-algebras are impossible: the argument uses this example's pure-edge square and its trivial vertex squares.


### Part D. Walking-arrow cotensors and tensor order

#### 1. Three distinct statements

The following must not be conflated:

1. An exponential law for two constant cotensors, `(C^J)^W = C^(W tensor J)` in the right Gray convention used in [L].
2. A proposed pointwise commutation `(lim_J D)^W = lim_J(D(-)^W)`.
3. A flattening law for a nonconstant diagram, `(lim_J D)^W = lim_(W tensor J)(D pulled back along projection)`.

Statement 2 fails even in a canonical strict Gray model with genuine finite lax limits. The counterexample below uses W the walking arrow and J a finite directed graph. It does not, by itself, refute statement 3 with the correctly ordered tensor. Establishing statement 3 for arbitrary V-algebras requires a cone-flattening theorem, not just the pointwise preservation statement.

#### 2. A full evaluation model

Let omegaCat denote the category of small strict omega-categories with the Gray tensor. Use the right internal hom `[A,B] = Hom_oplax(A,B)`, characterized by

    omegaCat(T tensor A, B) = omegaCat(T, [A,B]).

Define a Gray-enriched category K in diagrammatic composition order by

    objects of K: small strict omega-categories;
    K(X,Y) = [Y,X];
    [Y,X] tensor [Z,Y] -> [Z,X]: composition by evaluation.

Thus K reverses the ordinary arrows of omegaCat, but its incoming homs retain their indicated oplax orientation. This is the full evaluation construction of which [L, Section 3] uses a small selection of targets and homs. Interpret every T12 head by its canonical Gray value. The quotient interpretation in [P] sends every defining equation of V to an equality, so this is a V-algebra. Its inner structural compositions are strict, and its distinguished inner heads have their identity Gray values.

For every finite W,

    C^W = W tensor C.

Indeed,

    K(X, W tensor C)
      = [W tensor C, X]
      = [W, [C,X]]
      = [W, K(X,C)].

The isomorphism holds in every degree, since both degree-n cell sets are maps `D_n tensor W tensor C -> X`, and it preserves all compositions and faces. Its evaluations are precisely the vertex and principal entries specified in the problem. Hence it is a genuine cotensor, not only an object-level representing bijection.

For marked W one uses the strict omega-category freely obtained by adjoining strict inverses to the marked generating cells. Its maps into the incoming hom are exactly the diagrams obeying the marking; unique inverses introduce no further choices.

This model has all genuine finite lax limits. An explicit construction is the strict omega-category presented by the universal cone data. Start with the disjoint union of the categories D(v). At each indexing generator alpha of dimension k, adjoin the Gray cell `D_k tensor D(target alpha)` with its boundary attached by the already specified lower cone data and the diagram's structure cells. Impose the source, target, unit and composition relations of the cone. For a marked generator replace the walking k-globe by the walking strictly invertible k-globe. Equivalently one may take the colimit of this cell-and-relation presentation in omegaCat.

Maps from that presented strict omega-category to X are exactly the cone data in K with apex X. For degree n, tensor the whole presentation on the left by D_n. The Gray tensor preserves colimits, so maps to X give exactly the Gray-shaped n-transfor data. Associativity of the tensor fixes the same faces and composition prisms. This proves the genuine all-dimensional universal property, natural in X. This argument uses the existence and biclosedness of the Gray tensor, not the existence of a symmetric interchange isomorphism between its factors.

Primary reference: Ara-Maltsiniotis, *Join and slices for strict infinity-categories*, arXiv:1607.00668v4, Theorem A.15 and Section A.18 for biclosedness and internal-hom cell sets; Sections B.2-B.3 for the transfor interpretation. The model can also be read directly as the all-target extension of [L, Section 3].

#### 3. The noncommuting finite example

Let C be the tensor unit, let W be the walking arrow `0 -> 1`, and let J be the outward fork

    r -> s,   r -> t.

Take the constant diagram at C indexed by J. Then

    (C^J)^W = W tensor J,
    (C^W)^J = J tensor W.

These two strict two-categories are not isomorphic.

Identify the vertices of both with pairs `(w,j)`, with w in `{0,1}` and j in `{r,s,t}`. Their indecomposable one-arrows form the same product quiver: the three W-edges and the four J-edges. There are six vertices, seven indecomposable one-arrows, four length-two paths, and no longer nonidentity paths. Thus both categories have seventeen one-arrows including identities.

There are exactly two proper two-cells, one for each fork edge r -> j. In `W tensor J` their directions are

    (0,r) -> (0,j) -> (1,j)
       =>
    (0,r) -> (1,r) -> (1,j).

This follows from the tensor differential

    d(w tensor f)
      = w_target tensor f - w_source tensor f
        - w tensor f_target + w tensor f_source.

In `J tensor W`, after identifying the vertex pairs by transposition, the directions are reversed.

An isomorphism must preserve indecomposable one-arrows and therefore the number of outgoing indecomposable arrows at each vertex. In the first displayed source path, the middle vertex `(0,j)` has outdegree one. In its target path, the middle vertex `(1,r)` has outdegree two. Thus every proper two-cell in `W tensor J` goes from a path with middle outdegree one to a path with middle outdegree two. Every proper two-cell in `J tensor W` goes in the opposite direction. No isomorphism can have this property.

There are no additional proper two-cells that could avoid the argument: the two generating two-cells cannot compose or be whiskered by any nonidentity arrow, since their initial vertex has no predecessor and their terminal vertices have no successor. Above dimension two all cells are identities.

The program `q4_gray_fork_verify.py` checks the entire finite data. The product quiver has two automorphisms, exchanging the fork leaves or fixing them. Neither extends to an isomorphism between the two tensor orders.

#### 4. Consequences

The walking-arrow cotensor need not commute with a genuine graph-indexed lax limit when commutation means applying the cotensor to each vertex and retaining the indexing shape J. This is a failure in a model where all operations have their strict Gray values; adding missing transport equations to V cannot correct this tensor-order obstruction.

For a constant diagram, the order is unambiguous in this convention:

    (C^J)^W = C^(W tensor J).

The reversed order would amount to swapping the two tensors and is invalid in the finite example above. The correctly ordered flattening still holds in this evaluation model. A general nonconstant flattening theorem in arbitrary V-algebras is a separate question.

#### 5. A useful completeness consequence for low-dimensional Split

Suppose C has a genuine walking-arrow cotensor C^I. Let H = K(X,C), and let alpha be an arbitrary hom-two-cell `a => b` in H. Regard alpha as a one-transfor between the arrows a and b of H, with identity entries at both vertices. Such a transfor is exactly a square whose side entries are identities and whose square-filler entry is alpha.

The genuine isomorphism `K(X,C^I) = [I,H]` supplies a global two-cell c whose vertex entries are those identities and whose principal entry against the universal comparison lambda of C^I is alpha. Therefore

    alpha = E_(1,1)(c,lambda).

Every global three-cell into C is thus an outer elementary crossing against a universal arrow cone. More generally, the same construction with an (n-1)-transfor and identity endpoint data realizes every hom-n cell, for n >= 2, as a unary cylinder `E_(n-1,1)(c,lambda)`.

Accordingly, restricted V equations whose restriction is only that one global-three operand be an outer elementary crossing become unrestricted on those operands in any model with all the required arrow cotensors. This conclusion does not by itself force their values to identities, and it does not assert all higher Split schemas without checking the higher equation table.


### Part E. The quantifier in Q3's negative alternative

“Every such R is contained in ord in some V-algebra” is not the negation of the requested positive existence statement. An algebra whose targets are all ordinary already satisfies that statement, irrespective of what happens elsewhere.

The arrow countermodel [L] provides a less vacuous example. Its targets are X, C, and L. The incoming homs at X are terminal or empty, so X is ordinary. Its genuine arrow object L of C fails (I). Therefore L is nonordinary, and C is nonordinary too: ord at C would imply ord at its genuine arrow object. For any R with `ord => R => (I)` that is closed under genuine limits, L cannot satisfy R, and C cannot satisfy R because its arrow object would then satisfy (I). Thus R agrees exactly with ord on this algebra. Locality is not needed, and the non-local predicate P has the same restriction there.

The negative alternative as literally worded is therefore already true. It does not establish that a non-local reading is forced. The substantive existence question still needs either a nonordinary R-target in an actual algebra with all the required limits, or an impossibility theorem covering every eligible complete algebra. Part C proves neither of those alternatives.

### Part F. Verification and remaining work

#### F.1. Runnable evidence

The evidence archive places four complete programs at its root. They require Python 3 and no external dependencies:

```bash
python3 verify_q1_tag.py
python3 q2_verify.py
python3 q4_gray_fork_verify.py
python3 verify_q3_f2_arrow.py
```

All four recorded runs pass. The first checks the additional strict coordinate in Part A, including its composition laws, interchange, raising-index bounds, and distinct identities. The second checks the finite poset countermodels. The third checks the finite fork/arrow tensors and every possible quiver automorphism. The fourth checks the F_2 chain calculations, Split polynomials, endpoint actions, nonidentity witness, and two-edge obstruction.

The all-dimensional universal-property proof in the poset model is the thinness argument in Part B.1. The all-degree V audits are the equation-family proofs in Parts A and C. The programs do not enumerate the infinite theory or prove conservativity of a completion.

#### F.2. Outstanding statements

The following have not been proved here:

- that `(I)^sharp` itself is closed under every genuine finite lax limit;
- that ParObsSplit holds at a nonordinary target of a V-algebra with all genuine finite lax limits;
- that every local limit-closed reading between ord and (I) collapses to ord in every complete V-algebra;
- that general nonconstant tensor-flattening follows from V, even for the walking-arrow cotensor, without an additional compatibility theorem for flattening cones.

The first three are not settled by the Q2 counterexample, which uses a different local predicate. The last is not settled by failure of pointwise commutation: a correctly ordered tensor-indexed limit is a different expression. The F_2 obstruction applies to extensions preserving the specified old arrow universal property. It does not exclude a completion in which that cone loses universality and a new arrow cotensor is supplied.


### Sources

All repository sources were read at commit `1968fff73dbc924ad2d439a0f03c0eafca90fe32`. The archive records upstream Git blob identifiers and SHA-256 hashes of the copies used.

- **[P]** [directed-interchange-all-degree-presentation-2026-11-22.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md). Researcher Response 1, §§1–4: constructors, signed raising, guards, positive grading, and rigid auxiliary heads.
- **[T]** [lax-interchange-construction-or-impossibility-2026-11-19.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/lax-interchange-construction-or-impossibility-2026-11-19.md). Researcher Response, §2: equations (7)–(18), (20), and (21).
- **[r8]** [lax-interchange-every-dimension-r8-2026-11-20.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md). Researcher Response 1: the least admissible theory and free-object guard specialization.
- **[S]** [inner-split-family-2026-12-14.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/inner-split-family-2026-12-14.md). Researcher Response 1, §§2–5 and 9–10: provisional-table grading, arbitrary composite operands, and V + Split models.
- **[L]** [split-objects-lax-limits-2026-12-14.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/split-objects-lax-limits-2026-12-14.md). Researcher Response 1, §§2–6: chain complexes, genuine evaluation models, all-degree equation audit, and the Split counterexample.
- **[A]** [split-ord-lax-limits-all-shapes-2026-12-14.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/split-ord-lax-limits-all-shapes-2026-12-14.md). Researcher Response 1, Parts A–C: standard transfor prisms, ord closure, and identities on different bases.
- **[O]** [observed-split-limits-2026-12-14.md](https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/observed-split-limits-2026-12-14.md). Researcher Response 1: distinction between the observation conditions.
- **[AM]** Dimitri Ara and Georges Maltsiniotis, [Joint et tranches pour les infinity-categories strictes](https://arxiv.org/abs/1607.00668), Appendices A–B, especially Theorem A.15, §A.18, and §§B.2–B.3. Biclosedness of the strict Gray tensor, the internal-hom adjunctions, and the standard transfor interpretation. The countermodels and conditional predicate are proved in this report.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial. Q1 and Q2 are answered negatively, with replacement results; Q3 gets a local limit-closed reading of `split`, without a nonordinary example in an algebra having all finite lax limits.**

- *Scripts.* The evidence zip is in `tools/researcher-checks/local-marks-lax-limits-evidence.zip`. I copied it to a separate run directory and ran the four checkers with `python3 -B` from there; all exit 0: `verify_q1_tag.py` (the strict coordinate of Part A), `q2_verify.py` (the finite poset countermodels), `q4_gray_fork_verify.py` (fork/arrow tensors and quiver automorphisms), `verify_q3_f2_arrow.py` (the F₂ chain calculations, Split polynomials, nonidentity witness and two-edge obstruction). The all-degree claims are paper proofs.
- *Q1, no (Part A).* SI ("every incoming hom satisfies strict structural interchange") is a contextual equation mark closed under genuine lax limits (glue the four prisms of an interchange rectangle; Gray tensor preserves the gluing colimit; entry detection), but it has no entry-stable kill, invert or equation presentation (positive strictification lemma: F_V(Γ) → F_{V+SI}(Γ) reflects identities and keeps charges positive, plus an auxiliary detector). So genuine-limit closure does not characterize entry-stable presentations. Checked at argument level; the charge argument reuses the inner-split grading.
- *Q2, no (Part B).* A four-element Boolean lattice (a thin V-algebra) gives a local S whose cotensor hull is not closed under a binary product, with all proposed transport and commutation hypotheses holding; the empty cotensor shows locality need not pass to arbitrary hulls. Replacements: an exact local-type criterion, a finite-product/subobject sufficient condition, and the valid maximality direction. Whether (I)♯ itself is limit-closed is not settled.
- *Q3 (Part C).* **ParObsSplit**: for Split pairs observed by finite words of postwhiskerings and cut-0 principals, if the two observed values are actually parallel they are equal. Then `ord` ⇒ ParObsSplit ⇒ (I)♯ ⇒ (I); it is local; and it is closed under every genuine finite lax limit and marking (the boundary lemma makes entries of parallel cone transfors parallel, skeleton by skeleton, so the vertex predicate applies; detection concludes). Every object of every V + Split algebra satisfies it, and those include non-`ord` objects (the inner-split charge). The conditional form avoids the all-shapes Part C counterexample, whose observed values are not parallel. I checked the closure induction: it uses only the standard Gray transfor boundary, as required of a genuine limit. An F₂ modification of the split-objects arrow countermodel gives a nonordinary V + Split algebra with genuine arrow objects; a completion under all finite lax limits preserving them is obstructed, and existence of a nonordinary ParObsSplit object in an algebra with all finite genuine lax limits is open.
- *Part E.* Q3's negative alternative as worded is trivially true (the split-objects arrow algebra already forces any such R to agree with `ord` there), so it was not a useful dichotomy.
- *Consequences (S49(h′), owner: thread "Remove vestigial design elements"; also S48 split thread).* ParObsSplit is a **local** reading of `split` with `ord` ⇒ ParObsSplit ⇒ (I), closed under every genuine finite lax limit, and true of all V + Split objects: this is what (h′) asked for, and it improves on the non-local P = `ord` ∨ H. The remaining open point (a nonordinary example inside an algebra with all finite lax limits) concerns whether the reading is non-vacuous in limit-complete models; it does not affect soundness of a `split` limit clause read as ParObsSplit. No follow-up prompt from this thread; the owners decide adoption and any further question.
