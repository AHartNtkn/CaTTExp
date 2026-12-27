# Reading: one localisation row gives many first structures, and the finite basis prompt

*2026-12-27, S139, items P-4 and P-8. Thread "Check Kan extensions from the universe". Part I reads §§3 and 4 of `directed-universe-sheaf-model-check-2026-12-27.md`. Part II is the collapse test of `../conjectures/finite-basis-for-closure.md` (then in the outbox). By hand, argument level. §§3 and 6 have new arguments, unread.*

## 0. Outcome

1. **§3 there holds,** with one condition to state in the Observation (L-2). Proposition 1 and the W-type counterexample are right.
2. **Theorem 2 holds after two small repairs** (L-1, L-3). As stated its list of operations contains no walking arrow, so it never makes a category that is not a groupoid, and the categories K_n of the proof are not in F.
3. **Case 1 of what is left is closed** (§3 below): a law that uses recursion on a nested first structure can be rewritten without recursion. So with Theorem 2, all first signatures on groupoids are covered whose nested last structures are families of mapping spaces.
4. **The question does not collapse,** as far as I can find. No trivial yes and no known answer. There is a reason to expect **no**, from a known theorem: in arithmetic, alternating least and greatest fixed points give a strict hierarchy (§6). The prompt should say so, and it should ask about that case.
5. **The prompt does not yet stand alone.** Six edits, in §7.

# Part I. The localisation row

## 1. §3, the obstruction and the repair

**Observation (§3.1).** *Holds, with a condition (L-2).* The operations have to be given before κ is chosen. An "accessible functor of the inputs" in the sheaf model at κ could have a rank that grows with κ, since the site does. *Say:* each operation is given by an accessible functor on diagrams in 𝒞, applied to sections and then sheafified. Then κ is taken above the size of a presentation of each functor as a colimit of representables, and not only above its rank. With that, the tower lemma applies: representables keep the limit, and it commutes with colimits of size < κ. One also needs a weakly compact cardinal above the given set, which is more than one weakly compact cardinal.

**Proposition 1 (§3.2).** *Holds.* Local for 2 → 1 means L ≃ L × L by the diagonal, so L is a proposition. For a proposition, local for E′_d → 1 is (E′_d ⇒ L) ⇒ L. The two first structures have the same objects to compare with.

**The W-type.** *Holds.* I redid both steps.
- *All stages below ω.* Take a section w with label s over an open set that contains all stages n < ω. At n + 1 use t = s_{n+1}, which fails only there. So q(s) holds at n. This is for all n, so the branch is a section over an open set of the same kind. At the point 0 the ranks of these sections fall at each step. That is the contradiction.
- *Near ω.* If q(s) holds at ω, go to the branch. By well-foundedness some label fails at ω. Then t = s_ω shows that q(s) holds at every stage below ω near it, which is the first case. *One word to add there:* the first step is for open sets that contain all stages below ω and possibly not all isolated points.
- P′ holds at ω by the calculation of §2 there. So the two differ.

## 2. §4, Theorem 2

**L-1, the walking arrow is missing.** The list is 1, pullbacks, functions, totals, pushouts and Loc. All of them keep groupoids: a family closed under them can consist of groupoids only. But K_n is made with N × I, and Hom_K(b, k), used for representables, is a pullback of Fun(I, K). *Repair:* add the row I, with no inputs. It also gives ∅, as the pullback of the two points of I, and ∅ is used for "extended by ∅ on P" and for the empty diagram. The worked list of the notes has I by its rule on cores and homs, so nothing changes in §3.

**L-3, groupoid data.** The fixed objects have to be groupoids, except the K's. For a fixed category A, maps from A to a groupoid X are maps from |A|, and one has to know that |A| is in F. *This can be had:* on the cone K▹ := K × I ⊔_K 1, localise ∅ at the maps ∅ → y(k). The first local diagram is 1 on K, and its value at the cone point is |K|. It needs an index for the points of K, so Core(K), or any groupoid that covers it, in F.

**The proof.** *Checked, given L-1.*
- *The collage.* N → K is a left fibration in each fibre over P. So the homs from v_p to k are the colimit of T_p over K/k, which is T_p(k). Nothing is added inside K or P.
- *Locality at S_p → y(v_p).* S_p is ∅ on P, and there are no arrows from K to P, so maps from it see only X. Maps from y(v_p) are Z_p. So locality says that Z_p → Map(T_p, X) → Map(S_p, X) is invertible, which is a section and nothing more. ✓ The choice of the section is data, and it is kept in Z. That is right, since an operation is data.
- *Later stages.* A source S_p over B becomes a diagram on K_n by left Kan extension from the groupoid B, a total object. For a law, maps out of LS_p into a local diagram are maps out of S_p. ✓
- *Yoneda for terms.* A term is a natural map from Map(S_p, –) to the value at b on algebras, so it is a point of LS_p. ✓
- *The carriers are groupoids.* In the kernel the first structure is made among families of ω-categories. All sources Map(S_a, E) have S_a groupoids, so the fibrewise cores of E are a substructure, and E retracts onto it. So E is its core.
- *Sources.* A product over a of Σ_p Map(S_{a,p}, X) is a sum over choice functions, and an equation between two elements is a path in P and a pushout. ✓ This uses no axiom of choice, as it is the distributive law of Σ and Π.

## 3. Case 1 closed: laws with recursion on a nested first structure

Let N be a first signature with carrier X, where Y = μΔ′(X) occurs in sources. The usual exchange makes Y a further sort with the entries of Δ′. A law of N may use rec : Y → Z, the map given by a Δ′-structure on some Z made from X. For a general algebra of the exchanged signature Y is not initial, so rec has no meaning there.

> **Proposition.** Let Δ⁺ have the sorts X and Y, the entries of Δ′ for Y, and, for each use of recursion in a term of N, a new entry r : Y → Z **with the data that make r a morphism of Δ′-structures**. For each use of (unit), which compares a morphism h with rec, add an identification r ≡ h with the data that make it one of morphisms. In the laws write r for rec. Then the first structures of Δ⁺ and N agree: X is the same, and Y is μΔ′(X).

*Proof.*
1. *Algebras of N are the algebras of Δ⁺ in which Y is initial.* There the added data form a contractible object, since they are a morphism out of an initial structure, and paths between two of them.
2. *Every Δ⁺-algebra (X, Y) has such an algebra under it.* Put Y₀ := μΔ′(X), with its map i : Y₀ → Y. Sources are covariant in Y, so operations and laws restrict along i. The restricted r ∘ i is a Δ′-morphism out of Y₀, so it is rec, and likewise for the identifications. So (X, Y₀) is a Δ⁺-algebra, and (1, i) is a morphism to (X, Y).
3. *At the first structure (X, Y) of Δ⁺* there is a morphism (s, j) : (X, Y) → (X, Y₀), and (1, i) ∘ (s, j) is the identity. So s = 1 and i j = 1. Then j i : Y₀ → Y₀ is a Δ′-morphism over the identity of X, so it is 1. So Y = Y₀, and (X, Y) is an algebra of N.
4. By 1 it is the first one. ∎

*The new entries are allowed.* r ends in Z. If Z is a limit of carriers, it unfolds to entries into carriers. If Z contains another nested first structure, that is a sort already. The morphism data are cells between maps Δ′(Y) → Z, with sources in Y and X. Terms are finite, so finitely many entries are added. Uses of (nat) are removed first (`naturality-from-bodies.md`). For several nested structures repeat, inner ones first.

*Example.* X with c : List(X) → X and the law c(l) ≡ fold(l), for a given operation m : X × X → X with unit e. Add r : Y → X with r(nil) ≡ e and r(x :: l) ≡ m(x, r l), and the law c ≡ r. In the first structure Y is List(X).

# Part II. The collapse test

## 4. No trivial yes

- *Choice.* Classically closure under powers and sums is enough. The prompt excludes this.
- *One universal operation.* One may try a single operation whose parameter is a code for a signature. The types of the entries of a signature depend on the earlier ones, so such an operation is not a first structure of one fixed signature. Theorem 2 gets around it by iterating Loc, once for each stage. For last structures no such iteration is known.
- *Impredicative definitions.* The greatest predicate with P ⇒ Φ(P) is the union of all such predicates. That needs a type of truth values in F, which is not given.
- *Presentability.* The last structure of an accessible functor is the colimit of its small structures. "Small" needs a bound on arities, and this is where WISC comes in. The same argument gives the final coalgebra theorem with small maps of van den Berg and De Marchi ([arXiv:math/0508531](https://arxiv.org/abs/math/0508531)).

## 5. No trivial no

The sheaf model refutes lists of accessible operations only. Loc is not one of them, and the argument says nothing about a list that contains it. So no model known to us stands against Loc with a dual row.

## 6. A reason to expect no: alternating fixed points

Nested signatures contain the following. Let φ(P, Q) be a positive condition on predicates on a set D in F. For each P let μQ. φ(P, Q) be the least Q. It is covariant in P. So νP. μQ. φ(P, Q) is a last structure whose target is a nested first one. The nesting can go on: μνμ…

- **Known.** For predicates on ℕ in arithmetic, each further alternation of μ and ν defines new sets: Lubarsky, *μ-definable sets of integers*, J. Symbolic Logic 58 (1993); Bradfield, *Fixpoint alternation: arithmetic, transition systems, and the binary tree* ([BRICS RS-98-53](https://brics.dk/RS/98/53)), who gives an elementary proof. *I read the abstract of the second and only the title of the first.*
- **What it suggests.** Each operation of a finite list has a bounded number of alternations. Closing under it composes *closed* results. In arithmetic, composing closed definitions of level n does not reach level n + 1. If this carries over, no finite list is enough, and nesting depth is the hierarchy.
- **What is missing.** In arithmetic the quantifiers range over ℕ and the logic is classical. A family F also has function objects. With classical logic they give quantifiers over sets of numbers, and all these sets are in F at once. So the theorem does not apply as it is. One needs a model in which the truth values are not in F, for example sheaves over a space built for the purpose, with the alternation carried by truth values as P′ is.
- **It is not touched by Theorem 2 or §3.** There μ stands inside μ, and the two can be made one simultaneous μ. For μ inside ν there is no such exchange.

So case 2 of §5 there is the heart of the question, and the smallest open instance is **νP. μQ. φ(P, Q) for predicates.** The first thing to test is: given Loc and one row for greatest predicates, is νμ in F?

*If the answer is no,* closure under all signatures cannot be one finite list, and the binder over derivations, or a scheme, is needed for a reason about the maths. That does not yet favour the general rule: a universe need not be closed under everything. It can be asked to be closed under the operations we want, which are few (for Kan extensions and the adjoint functor theorem: `../kan-extensions-with-a-universe.md` §7).

## 7. Does the prompt stand alone?

No project context is left in it, and the definitions of family, operation and signature can be used. These should change before it is sent.

| | Edit |
|---|---|
| E-1 | §3, "one operation gives a large class": "a category K in F" has no meaning in case (G), where all objects are groupoids. Say: a category object whose groupoids of n-simplices are in F, uniformly in n. In case (D) add the walking arrow to the list |
| E-2 | §3 gives the list that goes with Loc nowhere. State it: 0, 1, pullbacks, function objects, dependent sums, pushouts, Loc, and in (D) the walking arrow |
| E-3 | §3, "The same proof works for any set of operations that are … accessible functors": add the condition of L-2 |
| E-4 | "Where this stops", item 1: delete. It is solved by §3 here. Say that laws with recursion are covered |
| E-5 | §2 or §3: add the alternation of least and greatest fixed points with the two references, as a possible source of a hierarchy, and what stands in the way of using it. Add the instance νP. μQ. φ(P, Q) |
| E-6 | §2: say whether families over ℕ made by iterating an operation of Λ are allowed. The review's own question allows them ("under runs"), the prompt does not mention them |

§4 of the prompt, the fallback, is good. With E-5 its second question should be asked for the nested case.

**Verdict: worth sending after these edits.** The lead question is general, it has no trivial answer, and either answer decides something for us.

## 8. Items

| Item | Owner |
|---|---|
| L-1, L-2, L-3 in §§3 and 4; E-1 to E-6 in the prompt | "Check whether finitely many operations suffice" |
| A reading of §3 here (recursion removed from laws) | the same thread |
| νμ for predicates: a model, or a derivation from Loc and a row for greatest predicates | the same thread, with the prompt |
