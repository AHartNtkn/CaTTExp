# A universe rule without a finite list and without "closed under formation"

*2026-12-27, S139. Thread "Check whether finitely many operations suffice", at the coordinator's request. Argument level, unread. It uses `conjectures/outbox/directed-universe-closure.md`, `-mere-closure.md` and `-last-gluing.md`, and the check `reviews/directed-universe-sheaf-model-check-2026-12-27.md`, called [SM].*

## 0. Outcome

1. **The sheaf model forces one thing:** a universe that is closed under all first structures must say so for generation with arities taken from the universe itself. Operations that are limits, sums, function objects or accessible functors do not imply it, however many there are.
2. **It does not force the clause "closed under what the kernel can form".** That clause comes from asking for more: that the universe be the *least* such family, given by a signature. An induction principle has to name every closure step, so all formations have to become one entry.
3. **Without leastness the clause disappears into a rule that the kernel has.** (form) is already one scheme over all signatures. The universe rule is a condition on it: *if every fixed place holds a small object, the result is small.* "Fixed place" is a notion of sheet §6, so nothing new is inspected.
4. **The conclusion is one statement of the form "this map is invertible":** the family has exactly one classifying map. Univalence is a case of it.
5. **It is not a new assumption beside the researchers' ones.** It is equivalent to their rule of unique classification, and the completion of a merely closed family satisfies it. So their proofs of T1–T12, soundness and canonicity carry over, relative to the same inputs.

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
- *What is still not pretty:* the premise at a generic point with a separate P. It would go away if the kernel could turn a term over x : ⊤ → P into a map out of P. For closed P that is the translation of `directed-universe-dependent.md`, a theorem about derivations and not a rule. I see no way to drop P from the statement at present.

## 6. Comparison with the two open rules

`reviews/universe-rule-design-suggestions-2026-12-27.md` came independently to the same idea: closure is a condition on (form), read at its fixed places. The differences:

| | the two open rules | (small) |
|---|---|---|
| family | any F, membership *merely*, codes in the completion | univalent F, unique codes |
| totals | a second rule | the second clause of "small", so one rule |
| context | any | closed |
| parameter P | none | in the statement |

- *The first row* is a choice of presentation, by Proposition 2.
- *The second row* answers item 3 of §4 there: totals need no form of signature of their own, if a small object may be given as the total of a map B → U.
- *Open contexts* look sound for (small) too. The type of a code asks that it agree along W → W′ for every variable W. It does: the fixed places are small, so they vary only by equivalences, and the terms of Φ agree by (nat) (§4, third row). To be written out with the soundness row asked for there.
- *The parameter cannot simply be dropped.* The suggestion reads a code for Fun(D_a, D_b) in the context a, b : ⊤ → C as a map C² → C. A term over a, b is not a map: the kernel has no rule that abstracts a point. Without the map there is no recursion on ℕ, so T8 is not reached. One needs either P in the statement or the translation of `directed-universe-dependent.md`, extended to the new rule, and that extension is again the rule with P.

So the form I would put forward is **(small), with P, in any context**.

## 7. Open

| Item | Owner |
|---|---|
| A reading of this note, §§3 and 4 first | to be named by the coordinator |
| A reading of "Canonicity for the revised rule" in `directed-universe-closure.md`, now the main input for canonicity | proposed: "Check canonicity of the closure rule", which reads the harder version |
| Whether to put (small) in place of mere closure as the baseline | "Design a universe of ω-categories" |
| Soundness of (small) in open contexts, written out (§6) | this thread; reader: "Check kernel derivations and decidability" |
| The generic point: can P be dropped from the statement? | this thread |
| The finite basis question (P-8) | this thread. It no longer blocks a design: it matters only if leastness is wanted |
