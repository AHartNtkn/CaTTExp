# A universe rule without a finite list and without "closed under formation"

*2026-12-27, S139. Thread "Check whether finitely many operations suffice", at the coordinator's request. Argument level. §§1–6 are **read, and the rule holds** (`reviews/universe-by-small-places-check-2026-12-27.md`); §§7, 7.1 and 8 are **read and hold** as well (`reviews/universe-open-soundness-check-2026-12-27.md`), and its points R-1 to R-3 are written in. The design taken forward is `universe-as-last-family.md`, called [L], which has the same condition in a better form. §7 also proves its rules sound in open contexts. This note uses `conjectures/outbox/directed-universe-closure.md`, `-mere-closure.md` and `-last-gluing.md`, and the check `reviews/directed-universe-sheaf-model-check-2026-12-27.md`, called [SM].*

## 0. Outcome

1. **The sheaf model forces one thing:** a universe that is closed under all first structures must say so for generation with arities taken from the universe itself. Operations that are limits, sums, function objects or accessible functors do not imply it, however many there are.
2. **It does not force the clause "closed under what the kernel can form".** That clause comes from asking for more: that the universe be the *least* such family, given by a signature. An induction principle has to name every closure step, so all formations have to become one entry.
3. **Without leastness the clause disappears into a rule that the kernel has.** (form) is already one scheme over all signatures. The universe rule is a condition on it: *if every fixed place holds a small object, the result is small.* "Fixed place" is a notion of sheet §6, so nothing new is inspected.
4. **The conclusion is one statement of the form "this map is invertible":** the family has exactly one classifying map. Univalence is a case of it.
5. **The parameter groupoid P has to stay** (§8).
6. **It is not a new assumption beside the researchers' ones.** It is equivalent to their rule of unique classification, and the completion of a merely closed family satisfies it. So their proofs of T1–T12, soundness and canonicity carry over, relative to the same inputs.

## 1. What forces the clause

Three wishes cannot all be met with the worked list of operations:

- (a) the universe is closed under every first and last structure with small data;
- (b) the universe is the first structure of a signature, so that there is an induction over it;
- (c) the signature has finitely many ordinary entries.

(b) and (c) with the worked list contradict (a), by the sheaf model. There are three ways out.

| Give up | Result | Cost |
|---|---|---|
| (c) | the researchers' general rule: an entry that binds derivations | a new kind of entry, which every comparison has to carry |
| nothing, but change the list | a finite basis, if there is one ([SM] §5) | open; known for a large class on groupoids ([SM] §4, unread) |
| **(b)** | **the rule of §2** | no induction over the universe |

What does (b) buy? Nothing among T1–T12 uses it. By the reading of the answers (§4.3, reason 3) its closed instances do not even force the family to be least, and give no induction over small objects. So (b) is the wish to drop, and the clause goes with it.

*Can a property of the universe replace closure?* One would like to say what small means by a few closure properties of the class itself, such as: subobjects and images of small objects are small, with powers and totals. The first gives the missing proposition P′ at once, since P′ ⊆ 1. But it cannot give everything unless choice is used. An algebra with countable sups is neither a subobject nor a quotient of something visibly small, and in set theory without choice a class closed under subsets, powers and replacement need not contain it: one expects this from a model like Gitik's, where all infinite cardinals below the class have cofinality ω. *(Expected, not checked.)* So this is no substitute.

## 2. The rule

**Declaration.** Closed constants K, a groupoid, and F → K. U is the classifier of this family with El → U (`directed-classifier.md`). It is a construction and not part of the declaration.

**Small.** An object X in a context is *small* if one of these is given:
- a point k of K with X ≡ F_k;
- a small object B, a map c : B → U, and an identification of X with the total object of c*El.

For a family T → P over a groupoid P let **Code_P(T)** be the groupoid of a point x of P, a point k of K and an equivalence T_x ≃ F_k. It is a last structure over old data.

```
(small)    P a groupoid,  T → P                                    closed
           x : ⊤ → P  ⊢  T_x ≡ U_X(Φ),  or T_x itself small,
                         with a small object at every fixed place of Φ
           ───────────────────────────────────────────────────────────
           Inv( Code_P(T) → P )
```

*In words: a family whose fibres are formed from small objects is classified by exactly one map to K.*

- *Fixed place* is the notion of sheet §6: the places marked K, among them the bases of carriers and the two objects of an extension X.N, at every depth. Terms inside the signature are not inspected.
- *One premise, for the generic point.* It is one derivation in the context x : ⊤ → P and not a test at each closed point. P is there because an operation on codes, such as (k, l) ↦ the code of Fun(F_k, F_l), has to be a map K × K → K, and the kernel does not turn a term with a variable point into a map.
- *Next levels:* the K and F of an earlier level are small at the next.

**Examples.**
- *Univalence.* Take P = K and T = F. Each F_x is small, so Code_K(F) → K is invertible. This says that paths k ≡ l are equivalences F_k ≃ F_l. So K ≃ Core(U).
- *ℕ, the point, the empty object.* P = ⊤. They have no fixed places.
- *Functions, ⊗, pushouts.* P is the groupoid of the inputs. For functions this is K × K, and the section of Code is the map K × K → K. Its diagonal and recursion on ℕ give T8.
- *Dependent totals.* P is the core of the object of a k with a map F_k → U. The fibre is small by the second clause.
- *The proposition P′ of the sheaf model.* P = ⊤. The fixed places of its signature are D′, E′ and 1, which are small. So it has a code.

*Two points from the reading.*
- The rule declares a universe. It is not the closure of a given family, such as the finite sets over ℕ, because at P = K it makes F univalent.
- The second clause of "small" can be stated without U: a small object B, a family q : A → B with the inverse of Code_{Core B}(q) → Core B, and an identification X ≡ A. The map c is then the one that q has by `directed-classifier.md`. This is the better statement, since U stays a construction.

## 3. Relation to the researchers' rules

> **Proposition 1.** For a given K and F, (small) is equivalent to the rule of unique classification of `directed-universe-closure.md` ("The proposed sheet").

*Proof.* That note shows that its rule is equivalent to three statements: (1) univalence of F; (2) a family over a groupoid with a presented generic fibre has a code map; (3) codes for totals.
- *From (small):* (1) is the first example. (2) is the case where every small object is given by a point of K. (3) is the case where T_x is small by the second clause. In each, a section of Code comes from its inverse.
- *To (small):* by (3) at the groupoid of all pairs (k, F_k → U), each object that is small by the second clause gets a point of K, by recursion on the clauses. This uses K ≃ Core(U), from (1). Then (2) gives a section of Code_P(T) → P, and by (1) this map is monic. ∎

> **Proposition 2.** Let a family satisfy mere closure. Then its completion (Core(U), the decoding) satisfies (small).

*Proof.* `directed-universe-mere-closure.md`, "The comparison": the image of the raw codes is the groupoid of completed codes, over P. So the conclusion of mere closure is that of (small) for the completed family, and the premises translate in the same way. A total in the second clause is the two-step diagram A → B → P of mere closure. ∎

So the two have the same models and strength for the universe itself. What (small) drops is the raw family: there are no codes that merely occur, no truncation in the statement, and nothing to choose.

*What carries over.*
- *T1–T12* use only the completed family.
- *Soundness:* K is the core of the category of small ω-categories, for one inaccessible. A family with small fibres has a unique classifying map. The size lemma for first and last structures is the old one.
- *Canonicity* gets simpler. The hard part for mere closure is that a closed code may have no raw representative, so representatives are added and then removed. Here the family is univalent, and the direct gluing argument of `directed-universe-closure.md` ("Canonicity for the revised rule") applies: a glued code is a syntactic code with a small object over it. The second clause of *small* is the old case of totals. This is relative to the same gluing inputs, and that section has not been read by us.
- *Checking:* the premise is a derivation with a small object named at each fixed place, so nothing is searched for.

## 4. Attempts to break it

| Attack | Why it fails |
|---|---|
| **Codes for a variable object** (O1): then ∅ → ⊤ gives ∅ ≃ ⊤ by (nat) | A variable W : ⋆ is not small, so no rule applies to it |
| **The two-state defect** (`-last-gluing.md` §1): the proposition "W merely has a point" is small whatever W is, and an open rule codes it | W stands at a fixed place of the core of W, and is not small |
| **A small signature whose terms depend on a variable W** | Its places are small objects. Its terms have types that do not mention W at a source or target, so by (nat) they agree along any W → W′, and so do the results. The rule is closed in any case |
| **Two copies of each code; the swap of a two-element set** | These need a choice of raw codes. Here the code is unique, and over the groupoid of two-element sets the classifying map exists |
| **Many parallel arrows over one arrow:** small fibres, large total | The second clause asks for a map B → U, so for a family |
| **Coding the class of all codes** | K and F are not small at their own level |
| **Codes for whatever cannot be shown too large** (`-last-diagonal.md`) | Every premise is a positive datum |
| **The sheaf model** | It is a model of (small) too, for K the λ-small sheaves with λ above the site. The family that fails there is the least one for the worked list, which does not satisfy (small) |

*What one loses.* The rule does not determine the universe: two inaccessibles give two models. One cannot prove that a small object was built by the listed steps. The comparison of two universes with the same seed is not derivable. If a wanted result ever needs one of these, the finite basis question of [SM] §5 is the way to get leastness back without a binder.

## 5. Under rule 14

- *Is it a special case of a better rule?* It is the size reading of (form): the rule that forms an object also says when the object is small. This is how type theories with universes state closure, one level annotation on each formation rule. Here there is one formation rule, so there is one annotation.
- *What is assumed?* That there is a closed univalent family with this closure. This is the inaccessible cardinal, and it cannot be derived.
- *What is still not pretty:* the premise at a generic point with a separate P. It cannot be dropped (§8).

## 6. Comparison with the two open rules

`reviews/universe-rule-design-suggestions-2026-12-27.md` came independently to the same idea: closure is a condition on (form), read at its fixed places. The differences:

| | the two open rules | (small) |
|---|---|---|
| family | any F, membership *merely*, codes in the completion | univalent F, unique codes |
| totals | a second rule | the second clause of "small", so one rule |
| context | any | any (§7) |
| parameter P | none | in the statement |

- *The first row* is a choice of presentation, by Proposition 2.
- *The second row* answers item 3 of §4 there: totals need no form of signature of their own, if a small object may be given as the total of a map B → U.
- *Open contexts* look sound for (small) too. The type of a code asks that it agree along W → W′ for every variable W. It does: the fixed places are small, so they vary only by equivalences, and the terms of Φ agree by (nat) (§4, third row). This is written out in §7.
- *The parameter cannot simply be dropped.* The suggestion reads a code for Fun(D_a, D_b) in the context a, b : ⊤ → C as a map C² → C. A term over a, b is not a map: the kernel has no rule that abstracts a point. Without the map there is no recursion on ℕ, so T8 is not reached. §8 has a model.

So the form I would put forward is **(small), with P, in any context**.

## 7. Soundness in open contexts

Let (small) be stated over any Γ, with K and F closed constants. This is its row for Theorem R (`theorem-r-proof.md` S.3), in the inductive model C. The argument is the one sketched as I-2 in `reviews/universe-inputs-section4-check-2026-12-27.md` §2, written out.

**Setting.** 𝒱^{(J)} is the category of J-diagrams with strong naturality, and K, F are constant diagrams. The data are P, T → P and the premise, in an environment of shape J. Inv is a proposition, so the solution space is contractible as soon as Code_P(T) → P is invertible in 𝒱^{(J)}. Faces and projections are then automatic.

> **Lemma.** Let U have an initial object and let p : U → 1. Let Δ be a signature in 𝒱^{(U)} whose fixed places are constant diagrams. Then Δ is p* of a signature Δ₀ of 𝒱, and its first or last structure is p* of that of Δ₀.

*Proof.* By induction on the length of Δ.
- *Expressions.* A fixed place is constant and a carrier occurs only covariantly. So every expression in a carrier diagram X is computed at each vertex. For a residual K\X with K constant, the value at u is a limit over u/U of terms in which only X varies, which is K\X_u.
- *Ends of cells.* An end u is an operation on all structures X of the earlier part, natural in X. The map p*(X_j) → X over j/U is a morphism of structures, because naturality in 𝒱^{(J)} is strong (H2(b)), so the component of u at j depends only on X_j. At a constant structure p*A, u is a map between constant diagrams on U. Since U has an initial object, such maps are the maps between the values. So the components of u at all vertices agree, coherently, and u comes from an operation u₀ on structures in 𝒱.
- *The structure.* So Δ ≃ p*Δ₀. Restriction along a projection preserves first and last structures (the weak H4′ of S.3). ∎

**The row.**
1. *Fibres vary by equivalences.* Let j be a vertex and x a point of P_j. On U := j/J, an end face with initial object j, x gives a point ⊤ → P|_U, which is an environment for the premise. A small object there is constant: a map ⊤ → K of diagrams on U is one point of K, so F_k is constant, and a total of c*El is constant if its base B is, since c is then a map between constant diagrams. By the Lemma the fibre T_x is a constant diagram on U. So for each arrow j → j′ the map from the fibre of T_j at x to that of T_{j′} at the image of x is an equivalence.
2. *Code is computed at each vertex.* Its only part that is not a limit is the equivalence T_x ≃ F_k. By 1 the diagram of fibres is locally constant, so this is the groupoid of equivalences at each vertex, with transitions by composition.
3. *At a vertex* the statement is (small) in C: each fibre of T_j is the structure of a signature with small places, or a small total. So it is small, and it has a unique code. ∎

**Consequences.**
- (nat) is sound with (small) in open contexts, by the same corollary as for the other rules.
- The premise is what makes this work. Without small objects at the fixed places, step 1 fails: with W → W′ in place of a constant, the fibre moves along an arrow and its code cannot.
- *Inputs:* H2(b), as for every row, and the size lemma in C.
- *Canonicity* is a separate matter. It needs the row in the diagrams of the syntax too, not only in C. There, step 1 gives an equivalence at a generic point x, and one has to pass to all of P. `reviews/universe-open-rules-canonicity-2026-12-27.md` §5.2 derives this passage from the rule itself.

### 7.1 The rules (lift) and (unit) of [L]

Here B is any object and F a family over it. Both may contain carriers of a signature, so in an environment of shape J both are diagrams that vary along J. U and El are constant. The premise is S small and e : S ≡ F_b at a generic b.

> **Proposition.** In 𝒱^{(J)} the pairs (h : B → U, k : h\*El ≡ F) form a contractible space, and restriction to faces and projections preserves it. So (lift), (unit) and (unit-β) are sound in every context.

*Proof.*
1. *Fibres.* Let b be a point of B_j. On j/J it is a point ⊤ → B, so the premise applies. S is constant on j/J, by induction on "small": El_a because a is a map between constant diagrams, a formation by the Lemma, F\*El because its base is constant by induction. So for j → j′ the map from the fibre of F_j at b to the fibre of F_{j′} at the image of b is an equivalence.
2. *Squares.* F is a family in 𝒱^{(J)}, so the transition F_j → F_{j′} preserves lifts. So F_j → B_j ×_{B_{j′}} F_{j′} is a map of families over B_j, and by 1 it is an equivalence on fibres. So it is an equivalence, by straightening in C (in the kernel this is (DESC-maps)⁺), and the square is a pullback.
3. *Classification.* At a vertex, F_j has small fibres, so the space Sol_j of pairs over B_j is contractible. By 2 a pair over B_{j′} restricts to one over B_j. A map from B to the constant diagram U is a compatible family of maps B_j → U, and k is a compatible family of the k_j, which restrict along transitions because the squares of 2 are pullbacks. So the space of pairs is the limit of the Sol_j over Jᵒᵖ, and it is contractible.
4. *Faces.* An end face of J restricts the limit to a part of J, and both spaces are contractible. This is (S-contr), and (unit) with (unit-β) is the package of the other (unit) rows of S.3, over this contractible base. ∎

*What it asks of F.*
- F is a **family** over B and not only a map with small fibres. Step 2 uses it, and "many parallel arrows" is the counterexample without it.
- The fibre at b is small **by the expression S, at a generic b**. This is evaluated at points of every B_j, so evidence at closed points would not do.
- Nothing else. F and B need not be closed, B need not be a groupoid, and neither has to be constant along J.

*Example.* In a signature with a carrier X and an entry d : X → U, take B := X and F := d\*El. The fibre at b is El_{d(b)}, which is small, and [F] ≡ d. Along X → X′ over U the codes agree by step 3. *Refused:* over B := ⊤ the family X → ⊤, and over B := X × X the cells x ≡ x′, since X stands in a place.

*Inputs:* H2(b), the size lemma, and the classification of small families in C.

## 8. Can the parameter P be dropped?

Let **(small₀)** be the rule for one object, in any context: if every fixed place of Φ holds a small object, or X is small, then Code_⊤(X) → ⊤ is invertible. It is (small) at P = ⊤. Univalence of F is then a separate assumption. The hope is that (small) follows, because a term given at a generic point of a groupoid comes from a map (`reviews/universe-families-over-a-groupoid-reading-2026-12-27.md`, claim (1) and §5).

**It does not follow.** That claim is about the rules of the present kernel. It is proved by recursion on the derivation, with one clause for each rule. A new rule needs a clause of its own, and the clause for (small₀) over a groupoid S is (small) at P = S. The next model shows that this clause cannot be supplied from the other rules.

> **Proposition 3.** There is a model of the kernel, (small₀) in every context, and univalence of F, in which there is no map m : K × K → K with F_{m(k, l)} ≃ Fun(F_k, F_l) over K × K.

*Proof.* Take C^{[1]}, the arrows X₁ → X₀ of C, which are presheaves on a category with two objects. It is a model of the kernel as in [SM] §1, with the trivial topology. A context is read as the space of its global data. This is allowed, since no rule of the present kernel has a premise at a generic point.
- *The family.* Let κ be inaccessible and X₀ a set with at least κ elements. Let K at level 1 be the groupoid of constant objects X = X with X κ-small. At level 0 let it be the groupoid of κ-small objects together with the component of X₀. This is a sub-object of the universe of C^{[1]} at a larger bound, so the family F on it is univalent.
- *(small₀).* A point of K is a point at level 1, so a constant κ-small object. If B is constant, a map from B to the classifier of F is determined at level 1, so it takes only κ-small constant values, and its total is constant and small. By the Lemma of §7, for the shape [1], the first or last structure of a signature with constant fixed places is constant. It is κ-small by the size lemma, so it has a code, and this is unique. With a diagram shape J as well, a point of K is still constant.
- *No m.* At level 0, m(X₀, X₀) would be a code for Fun(X₀, X₀). This set has more elements than X₀ and is not κ-small, so no point of K has it as its fibre. ∎

So with (small₀) alone there is a code of Fun(F_k, F_l) for given k and l, and no family of codes. Admissibility of "generic point ⟹ map" is *lost* when (small₀) is added.

**What P is worth.** Univalence makes Code_P(T) → P monic. So (small) follows from (small₀) and univalence as soon as one has the test

> (GM) a monic map of groupoids through which a generic point lifts is invertible.

Conversely `directed-universe-local-descent.md` §3 derives (GM) for closed maps from closure over parameters. So, for closed data, **(small) is the same as (small₀), univalence and (GM)**, relative to that section, which I followed only in outline. (GM) is a test at generic points, which the sheet lists as not wanted (§11), and the model above refutes it at Code_{K×K}.

**Verdict.** Keep P. The alternative is a second rule of a kind that the sheet has removed. P has a plain reading: closure has to hold for families of small objects and not only for one at a time.

*A second model.* "Check canonicity of the closure rule" found a model of the same kind independently, with one more component at one stage (`reviews/universe-open-rules-canonicity-2026-12-27.md` §2). It also derives (GM), there called (mono-point), from the generic premise of the universe rule in any context.

*The rule of [L].* It has no P. But its (lift) goes from a generic b of B to a map B → U, so B is in the place of P and the step is part of the rule. The model above refutes any version of (lift) that gives only a code at each b. So the generic premise of (lift) is not a detail that an admissibility argument could remove.

This also settles the difference with the two open rules (§6): as stated, without P, they do not give the map C² → C.

## 9. Open

| Item | Owner |
|---|---|
| Canonicity of [L], closed and then open instances, with the row in the diagrams of the syntax | "Design a universe of ω-categories"; reader "Check canonicity of the closure rule" |
| The finite basis question (P-8) | this thread. It no longer blocks a design: it matters only if leastness is wanted |

*Closed:* "Canonicity for the revised rule" of `directed-universe-closure.md` was read by "Check canonicity of the closure rule", and it holds relative to S107 and the size proof. Whether (small) should be the baseline is settled: [L] is.
