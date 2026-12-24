# Raw closure, temporary representatives and canonicity

S139. Work in the inductive theory with the [relative gluing inputs](directed-universe-gluing.md#inputs-and-scope). Consider the [image rule](directed-universe-mere-closure.md#one-change-to-the-closure-rule) applied to the actual closed diagram, with no substitution of its parameters. Earlier generators and totals may be lower coefficients, including the raw ones. Write H_i(t) for the inverse data of the relative image projection at level i.

The difficulty is a failure of closed witnesses. Even the terminal category merely has a representative. The [swap of tags](directed-universe-mere-closure.md#why-simply-gluing-the-image-inverse-fails) precludes choosing one by a closed term. There is nevertheless a way to do the gluing calculation with the original raw diagrams.

**Result for review.** [Section 4](#4-a-raw-rule-with-local-presentations) gives a relative canonicity proof with no completion substitution. It permits local choices in the presentation premises. For the original rule with no such choices, [§3](#3-what-the-literal-raw-rule-already-proves) proves descent for a single point context. [Section 5](#5-a-test-for-the-remaining-step) isolates the extra statement needed in general.

**Update.** [Removing dependent local presentations](directed-universe-dependent.md) gives a proposed proof of the implication in §5 for arbitrary finite derivations after unfolding. It constructs the covers used below. The local proof here is independent of that translation.

The [local descent calculation](directed-universe-local-descent.md) eliminates local premises presented by covers, treats tests for closed monic maps, weakens the refinement criterion to decoded families, and isolates a smaller sufficient inference for readout.

## 1. Adjoin witnesses on the syntactic side only

Fix the finite dependency list of a closed observation. Let S₀ be the term model with these raw blocks. Include the terminal-object instance at a level where it will be needed. At stage n+1, for each closure block H_i(t) on P and each term x : 1 → P of S_n, add a fresh **parameter**

    r : 1 → R_F(t)_x.

Here F is the generating family at i. The fibre includes the identification with x. A parameter has no equations beyond its type. Take the union S∞. The construction is external and uses a set of parameters, since each stage has set-sized syntax. Fix the semantic bounds above the whole presentation as in the gluing argument. Every term, judgment and witness of a path has finite support, closed under dependencies by induction on stages. Ordinary weakening of presentations uses the same heads. The syntactic path and saturation calculations apply over these contexts, or one can take the filtered union of the term presentations. All the finite limit and cotensor comparisons used for the syntactic points are still available by the same rules in this syntax.

No stage needs all the choices to be made in an internal family. Even consistency of finite parameter contexts can be checked externally in the full model. Start with its closed raw instance and extend the finitely many parameters one at a time using the image inverses at the points already chosen. This check also distinguishes these parameters from a section of the raw cover.

Write G for syntactic points in S∞. Then for every original block

    G R_F(t) → G P                                       (1)

covers on objects. A point has a term representative, and the term occurs at a finite stage. Its parameter at the next stage gives a point with the required comparison. There is no claim of a section of (1).

**Which theory is being glued?** Interpret only the original syntax, with syntactic projection the inclusion into S∞. Never ask for a lift of a new parameter. For an open old term allow environments with syntactic values in S∞. This is the ordinary relative argument with the target syntactic presentation enlarged. In particular a point of a semantic base has a syntactic component represented by an actual term of the enlarged syntax, so the generic-point calculation still works. A construction taking arbitrary generalized elements in place of terms would have to justify that step separately. The enlarged syntax has all old constructors in these contexts, and the new nullary symbols have constant cylinders in the syntactic calculations. The relative first and last rows have fixed syntactic part in S∞. They do not require interpreting a body of a fresh symbol. At readout the result is consequently an identification in S∞.

### The new gluing row

For a raw generator π : F → K use the semantic groupoid of triples

    (k in GK, L a small category, v : L → (GF)_k)

with equivalences of the data. Decode the triple by L. This is the family lift of [the comparison proof](directed-universe-closure.md#canonicity-for-the-revised-rule), which assumes no univalence of π. Use c for semantic parts. For a raw closure instance t = q ; b the two ordinary generic premises imply that X = (T_c)_p is small for every p in P_c. Indeed at a slot the *glued image* witness gives mere semantic membership by the [relative image calculation](../../reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md). A representative suffices to bound the semantic object up to equivalence. The relative size lemma handles its old signature, and the fibration test on q allows the small sum over each base fibre. The entire semantic triple groupoid and its total at a lower level are below the next bound. Thus this step permits raw lower coefficients and raw dependencies in the diagrams, cell ends and proofs.

The same representation calculation as in the comparison proof gives an equivalence

    R_c ≃ P_c ×_{GP} G R_F(t).                            (2)

Indeed over the indicated syntactic representative with code k and induced equivalence d on syntactic fibres, the remaining data are

    L small,    v : L → (GF)_k,    h : X ≃ L,    v h ≃ d w,

where w is the comparison of X to the syntactic fibre. This space contracts by precomposition with h and semantic univalence, with centre (X,d w,id,refl). The calculation is relative to the representative. It needs no uniqueness of that representative. In particular we have no reason to replace the right hand side of (2) by P_c.

By (1), (2) covers P_c. The semantic projection just proved to cover factors through the semantic part of the glued image. This latter map to P_c is monic by componentwise pullbacks and the glued diagonal test, so it is invertible. See [the two directions of the image argument](directed-universe-proof-audit.md#the-two-image-arguments). No preservation of images by G is needed. Its syntactic projection is already invertible by the original raw declaration. Componentwise invertibility lifts the specified inverse data. This completes the induction on the original blocks.

**Result.** The old readout at a numeral or at a free pasting shape gives a canonical term and a comparison to it in the syntax with temporary parameters. The canonical term has no new parameters. Abstract the finite support of the comparison. Its type is now proved under a list

    r₁ : 1 → Z₁, …, r_n : 1 → Z_n(r₁,…,r_{n−1}).          (3)

Each Z_j is a groupoid with an old proof of mere inhabitation in the preceding context, by pullback of its original raw image inverse. No new interpretation or closure rule is used to show this.

## 2. A proposition detected by smallness

Here is a way to remove a generic parameter using the raw rule itself. It avoids any assumption that the term in a point context gives a map out of the groupoid of points.

Let P be a proposition represented by a groupoid, of arbitrary size. Fix a level with the terminal object represented. We construct an object W with the following two properties in the old calculus with these data.

1. Over P the constant family W is contractible.
2. A completed code for W at this level gives a point of P.

Write D → C for the completed family on the core. Form the groupoid A of codes a for groupoids D_a with contraction data for D_a over P. Call the decoded family E → A. The extra data are properties. In concrete terms include a map P → D_a and a path over P from the resulting constant endomorphism to the identity. Equivalently ask for inverse data for P × D_a → P. Use relative function objects over groupoids and the inverse tests on maps. Over P, A is contractible. A code for the point gives the centre. On restriction to P the contraction data give equivalences to the point, hence paths of codes by univalence. The witnesses are properties, so these paths lift. This argument uses families over P throughout.

On groupoids write

    B(X) = Σ(a in A) Fun(E_a,X).

This is an allowed covariant expression. Its last presentation has legs V → A and V ×_A E → X, using the fixed extension by E → A. The domain of the family consists of groupoids and X will be a groupoid. In particular B(X) is a groupoid in that case. If X is contractible over P then so is B(X), since its base and all its fibres there are contractible.

Use the first signature with a groupoid carrier X and entries

    node : B(X) → X,
    c : P → X,        k : pr_P ; c ≡ pr_X   on P × X.

The groupoid datum is the first one of [sheet §8](../../../spec/kernel-summary.md). The two projections in k refer to the product with the fixed coefficient P. Write W for its first carrier and N for its node. The last two entries give property 1. For maps between two carriers contractible over P the extra preservation data for c and k are contractible. Indeed with source over P, maps over P into the target times P form a contractible space. The same applies to paths with prescribed ends. The groupoid datum is preserved by every map of groupoids.

**Injectivity of the constructor.** B(W) is itself contractible over P. Give it node B(N) and the contraction entries. The map N is a structure morphism to W, using the identical composite for the node comparison. Let out : W → B(W) be the first lift. Then out ; N ≃ id by uniqueness on W. The node equation gives

    N ; out ≃ B(out) ; B(N) ≃ id.

Functoriality here is postcomposition in the fixed family of function objects, also the action of the covariant expression by (nat). Thus N is an equivalence.

**The diagonal.** Given a code for W, its groupoid and contraction data give a label a in A with an equivalence e : E_a ≃ W. Put n = N(a,e). Form the subobject

    J = { w in W,    Path_W(w,n) → P }   with projection j : J → W.

The displayed maps form a proposition, so j is monic. Over P it is an equivalence and J is contractible there. We claim J is closed under nodes. On B(J) write b = (a′,f) with f : E_{a′} → J. A path from N(a′,f ; j) to n gives, by out, an identification of the labelled families of children (a′,f ; j) and (a,e). Thus n has a preimage in J, by transporting the inverse image of n under e. Its second component applied to its comparison with n gives P. This constructs the required map of path spaces into P. More explicitly perform the construction over the pullback of B(J) and the point n along B(j) ; N, using the universal path there. Transpose along that path family. No inference from a pointwise assertion to a section is needed.

In terms of maps, let H be the pullback carrying that path. Over H the universal child map to J has composite to W identified with the pullback of e, after the identification of branch objects. It therefore supplies a map H → J over the constant n by applying the inverse of this equivalence to n. Evaluation of the second component on the same comparison gives H → P. This is the map used in the transposition above.

Use this factorization for the node of J. With the contraction data, j is a morphism. The first lift W → J followed by j is equivalent to the identity. Evaluating at n and applying its second component to the path back to n gives P. This proves property 2. There is no assumption that A or E is small. In particular one must not apply ordinary closure of small signatures directly to this W.

## 3. What the literal raw rule already proves

Let Z be a closed groupoid with an inverse of Im₁(Z → 1) → 1. Suppose an old derivation in the declaration prefix with just z : 1 → Z added gives a point of the closed proposition P. Then the literal raw rule gives a closed point of P.

Use the constant family Z × W → Z for b and the identity for q. At the generic z the derivation supplies P, so W is equivalent to the point by §2. Present that fibre by the empty last signature. The other generic fibre is a point. Apply the raw rule to this actual diagram. Its conclusion gives membership of the constant W over Z. This is a factorization of Z → 1 through the image of the representation problem for W over 1, by relative pullback stability. Since Z covers 1 and the image is monic, the latter is all of 1. The image comparison gives a completed code for W. Section 2 gives P.

This is an admissible inference using one additional **closed instance**, with no point abstraction rule. It applies equally to a finite list of independent choices by taking a product. More generally if (3) is realized by a tower of actual groupoid maps over 1 with each projection a cover, take Z to be its total. Here realization needs only a substitution from the single generic point to the list, together with the cover of 1. No inverse substitution is required.

In particular this proves the full readout for the literal rule whenever the finite support extracted in §1 has such a realization. There is a specific issue for a general support. Already the second parameter might be a representative over x(r₁) for an arbitrary old term

    r₁ : 1 → Z₁  ⊢  x(r₁) : 1 → P₂.

If supplied a map Z₁ → P₂ agreeing with this term at the generic point, one can pull back the representation family along that map. The judgment as written supplies no such map. The [generic point abstraction problem](../../g-abs-uses.md#1-the-separation-and-the-present-kernel) is relevant here. Simply applying the previous paragraph successively would declare a new closed instance in the still open context of r₁. That is not allowed. Nor can one assume a product of all the fibres of a cover is inhabited. Such a point would be a section.

## 4. A raw rule with local presentations

Here is a version for which the proof closes for **all raw diagrams**. Keep exactly the generators, the slots and the conclusion of the literal image scheme. Make one change to what counts as a presentation at a generic point.

> In either generic premise one may first introduce a finite list of points of groupoids. At each step supply, in the current point context, the groupoid and a point of its image over 1. Check the usual presentation in the resulting context. Discharge the list with the generic premise.

It suffices to allow just fibres of the representation projections of previously declared instances, with their image witnesses by pullback. The empty list admits every literal raw instance. The list has no scope in the diagram or conclusion. The rule gives no elimination from a truncated type into a type of representatives. It is a single scheme with an ordinary finite telescope of local hypotheses and a typing derivation for each image witness. No univalence or completion term appears in it. Check in dependency order as before. There is no new operation on open terms, so abstraction of the closed heads for (nat), raw equality of boundaries and uniqueness of types are unchanged.

**Soundness.** At any model point of the generic base, the first extra groupoid is inhabited up to cover. For each choice the next one is inhabited up to cover. At the end the given comparison and the old size lemma establish smallness of the original fibre. Work backwards, eliminating each mere existence into that same property. In the full model one may equivalently make the finitely many choices at this one semantic point. No simultaneous choice over the base enters the argument. The old small-sum calculation with Fib(q) and the image property give the conclusion. Raw lower coefficients use the original ladder of size bounds on generators.

**Gluing.** Apply §1 to a finite list of instances of this version. For the generic fibre calculation, fix the glued point and interpret the first additional image witness in that environment. The semantic image calculation implies mere existence of a semantic point of the specified groupoid. Its comparison provides a syntactic point in S∞, so together they give an extended glued environment. Repeat, allowing the next groupoid to depend on everything chosen so far. The old presentation in the last environment gives the bound on the initial semantic fibre, independently of those choices. This is the only change to the gluing row. In particular (1) still uses only the original closure blocks of this finite proof, and no parameter of the enlarged syntax needs a preassigned semantic lift.

**Descent of the readout.** Let P be the space of comparisons at the fixed boundary between the given term and the canonical result of §1. The proposition check is given below. Use W of §2 in the original syntax. Make **one** new declaration, over 1, with b : W → 1 and q the identity. To present the fibre of b use (3) as the temporary list. Its image witnesses are available from the original blocks. The abstracted comparison gives P there, so the contraction of W presents this fibre by the point. The fibres of q are points with no choices. The resulting closed image inverse gives a completed code for W, hence a closed comparison by §2. The derivation only needs this final instance after the readout. It was not a premise of the gluing proof, so there is no cycle.

**Why the comparison is a proposition.** At ℕ use its set property. For the [free pasting shapes of the canonicity theorem](../../canonicity-new-kernel-assembled.md#02-the-theorem), use the [string calculation](../../descent-and-what-it-gives.md#45-pasting-diagrams). Their cores are sets and the same holds at every iterated hom. Indeed the ordered vertices cover by the full image argument there. Between distinct vertices there is no equivalence since one direction is empty, and each endomorphism object is terminal. Thus the vertex set maps equivalently to the core. Each forward hom is a finite product of smaller pasting shapes. Iterate the argument, using preservation by products and the empty case. Equivalently for a fixed finite cell dimension take maps out of its disk, using the sums over endpoint pairs and this same hom recursion. These spaces are sets. The space of cells at prescribed boundaries is still a set by the corresponding finite pullbacks, since all the boundary disk mapping spaces are sets too. Thus the path space between two such cells is a proposition. At an invertible boundary use the old identification of invertible cells with paths, also on higher comparisons. These spaces are objects of the theory by the fixed disk, fibre and core constructions. A point of the path object at the two terms gives the required cell by evaluation. This uses the pasting-shape scope of the original readout. There is no assertion that spaces of maps into arbitrary higher inductive presentations are sets.

**Conclusion.** Relative to the old gluing inputs this proves canonicity at the stated observations for the raw rule with local presentations. It also gives the directed universe applications of the literal scheme since the old declaration trees still check. The local check is more permissive, and the canonical comparison may use a declaration depending on that permission. A proof in the enlarged system alone does not give a derivation in the literal system. For the latter the missing step in this argument is descent of (3) without the local list.

## 5. A test for the remaining step

There is a narrower target than abstraction of all point-dependent terms. For the literal scheme it suffices to establish the following implication at old observation boundaries.

    z closed, v canonical, (3) ⊢ z ≡ v
    ───────────────────────────────────
              ⊢ z ≡ v

Only lists built from the original representation fibres have to be considered. The bottom derivation may use further legal closed instances of the literal scheme. The implication is sufficient by §1. It is also necessary under the old separation of canonical values. Indeed, if canonicity gives z ≡ v′, take the two comparisons together in a full-model interpretation of the finite parameter context. It exists by successive choice at the finitely many points. For numerals this forces equality of the two natural numbers. For the free pasting shapes it forces equality of the two strict values in the gaunt shape. The [coherence argument at fixed ends](../../canonicity-without-marks.md) then joins the canonical values in the old syntax. Thus the implication asks for precisely the reflection of these comparisons, without any choice principle for raw codes.

Here is a useful sufficient condition that allows refinement. Start at Z = 1 with the empty list instantiated. Given an instantiation of the first j parameters in the context z : 1 → Z with Z covering 1, consider the next required base term x(z) : 1 → P. It suffices to find a cover Z′ → Z and a map Z′ → P agreeing with x at the pulled-back generic point. Pull the raw representation projection back along this map. Its total covers Z′. At the new generic point use the projection to Z and the comparison at x to extend the list. The composite still covers 1. Induction and §3 finish. This only needs agreement on a refinement, and only for the base terms occurring in the finite witness support. The proof here supplies no such refinement for a general old term. Allowing the local list in §4 avoids this requirement entirely.
