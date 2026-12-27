# Reading of first structures over ⋆: strength, existence and sizes

*2026-12-27, ledger S139. Thread "Verify the repaired inner interchange proof". It reads §§3, 3a and 4 of `structures-over-the-sort.md`, and its §7 where that compares with the researchers' notes. The rules (§§1, 2, 5, decidability) are read in `structures-over-the-sort-check-2026-12-27.md`. Argument level. The models are the ω-categories in ZFC.*

## 0. Verdict

**The proposal holds in the parts read here, with two repairs (E-1 and E-2), and it needs less than it says.**

1. **Existence.** The cardinal in §4 is not what the proof uses. It uses *one small collection of objects that is closed under the values*. For signatures that are full in ⋆ this is also necessary (Theorem 1).
2. **Strength.** Most lists need nothing beyond ZFC, for example ℕ, function objects, finite limits and finite colimits together. One inaccessible is the price of `fun` and `sum` *together*. Each nesting of first structures over ⋆ inside a value costs one more step, "a limit of the previous kind". So the whole scheme needs, for each finite d, d-fold inaccessibles above every cardinal (Theorem 3), and no more.
3. **"Every definable closed unbounded class has an inaccessible member" is enough and much more than is needed.** No Mahlo cardinal is needed.
4. **Compared with induction–recursion.** The restriction on values is the same as in Dybjer and Setzer. The scheme is weaker because the target is ⋆ only. In theirs it can be any type, for example a type of operators on families.
5. **The condition "the value may not mention the carrier" is right,** and it can be justified exactly (§4).
6. **Sizes.** §3a does what Anthony asked: no index is built in, and every definable size is one. Universes above a family of universes exist, and already without the super universe V. Orders with an infinite descent, such as ℚ, cannot be a *family* of universes. As notation in a proof they are harmless (§5).

| | What | Where |
|---|---|---|
| E-1 | The source of `next` has to be a core. As written, its value is not a family over the source | §3a |
| E-2 | A carrier has to be allowed over an object and over ⋆ at once. `next`, and every family of universes, uses it | §1 |

## 1. Repairs

**E-1. `next`.** Its source is { a in Core X, c : El_a → X }. An arrow c → c′ of this source is a transformation, so a map of families c ; El → c′ ; El. A family over the source would have to turn it into a map U(c ; El) → U(c′ ; El). There is none: a map between two seeds puts neither of them into the universe of the other. For `sum` there is no such problem, since ∫ is a functor of the family. So write
```
next : Core{ a in Core X,  c : El_a → X } → X     over  (a, c) ↦ U(c ; El)
```
All uses in §3a are of this form: they apply `next` at points. For recursion over ℕ into V, the target is Core{ a in Core V, c : El_a → V }, which is an object.

*Fixed values.* This reading uses "fixed" as it stands after the [reading of the rules](structures-over-the-sort-check-2026-12-27.md) (its N-1): the fibres of families over Γ are leaves too. `up` and `seed` need that. One addition: inside a value, the family El′ of a first structure X′ over ⋆ that stands in E counts as fixed as well. In a tower defined by recursion (§5 below), the values are fibres of this kind.

**E-2. Two bases.** w is a family over the whole source, and only its fibre at a generic s is given by E. When E is a first structure over ⋆ that depends on s, the family has to be formed as one first structure Y over the source S, with its own El′ : (Y ▸ ⋆). So Y lies over S and over ⋆. §1 says "over ⋆", the sheet says "over B", and ⋆ × B is not an object. Allow *X : ⋆ over B and over ⋆*, that is, p : X → B and El : (X ▸ ⋆), and entries over a pair (b, w). The proof of §4 covers it with the base B × V. For S a core, Y → S is a family for free. So E-1 is used here too.

## 2. Existence

Let Δ be a first signature over ⋆, with parameters in C. For a full part W of ⋆ with a set of objects, let S(W) be the source of an entry with (W, El) in the place of the carrier. Say that W is *closed* if, for every entry, the value w_s is in W for all s in S(W). First structures over ⋆ that stand in a source of Δ are included in "every entry".

> **Theorem 1.** (a) If there is a closed W, then Δ has a first structure in C. (b) If Δ says "X full in ⋆", the converse holds: the first structure is itself a closed W.

*Proof.* (a) This is the proof of §4 with V := W. Step 1: W is an object, every w is a map into it, and "full in ⋆" becomes "full in W". Step 2: for a structure (Y, F) let Y′ be the full part of the y with F_y in W. It is a structure, since w at arguments in Y′ is in W. Step 3: El ≡ h ; F, so h lands in Y′. (b) X → ⋆ is fully faithful, so S(X) is S of its image. The entries of X say that the image is closed. ∎

No cardinal occurs, and V need not be all κ-small objects. The first structure does not depend on the choice of W, since its universal property does not mention W.

> **Theorem 2.** Assume that the first structures inside the values of Δ exist. If every source of Δ commutes with λ-filtered unions of full parts, for one regular λ, then a closed W exists in ZFC.

*Proof.* W₀ := ∅, W_{i+1} := W_i with all values at arguments in S(W_i), and unions at limits. Each is a set, by replacement. W_λ is closed. ∎

This covers every source in which nothing of the shape El_a → X occurs, for a a point of the carrier: Core X × Core X, X, Arr(X), diagrams of a fixed shape K, and maps F_k → X out of the fibres of a fixed family.

| Entries, beside "full in ⋆" | Needs |
|---|---|
| seeds only, Img(F) | nothing |
| ℕ, `fun`, finite limits, finite colimits, products over fixed objects | nothing |
| Ty; recursion with objects as values; towers of length ℕ | nothing beyond what one step needs |
| ℕ and `sum` | nothing: the countable sets already model it |
| ℕ, `fun` and `sum` | one inaccessible above the seeds, and exactly this |
| the same with `next` | an inaccessible limit of inaccessibles, and exactly this |

So "with `sum` and `fun` one gets an inaccessible" is right, and it is the combination that costs. *Exactly:* let κ be the supremum of the sizes of discrete sets in a closed W that has ℕ, `fun`, `sum`. For a set S in W, Fun(S, ℕ) is in W, so κ is a strong limit above ω and is not reached. If κ had a cofinal family over a set S in W, `sum` over it would be a set of size κ in W. So κ is regular. ∎

*A practical consequence.* Tests that use only ℕ, function objects and finite limits and colimits have a universe that costs nothing.

## 3. Strength of the whole scheme

*Depth.* A value has depth 0 if no first structure over ⋆ in it depends on the source. Otherwise its depth is one more than the largest depth of a value in those structures. A signature has the largest depth of its values. First structures over ⋆ in its sources count too, with the depth of their own values. So U(F) has depth 0, V has depth 1, and the first full part closed under V(–) has depth 2.

*Cardinals.* κ is 0-good if it is inaccessible. It is (d+1)-good if it is inaccessible and a limit of d-good cardinals.

> **Theorem 3.** (a) If κ is d-good, Δ has depth ≤ d and its parameters are κ-small, then the κ-small objects are closed for Δ. So μΔ exists, and it has at most κ objects. (b) With Core, set truncation and the operations `next` of all lower depths in the list, the nested universe of depth d gives a d-good cardinal above its seeds.

*Proof.* (a) Induct on d. For d = 0 the values are built from κ-small leaves by the formations of sheet §6 and by totals. This is the size lemma. For d + 1, take a value E at κ-small arguments. A first structure over ⋆ in it has depth ≤ d and parameters below κ. Choose a d-good λ < κ above them. By induction the λ-small objects are closed for it. So it has at most λ objects and λ-small fibres, and is κ-small. The rest of E is depth 0 over these.

(b) Let W be the image of the universe, and κ the supremum of the sizes of sets in W. By §2, κ is inaccessible. Let S be a set in W, and let Y be the universe of depth d − 1 with seed S. By `next`, Y is an object of W. By induction the sets in Y give a (d−1)-good κ′ above |S|. The set π₀(Core Y) is in W, and it has at least κ′ elements, since sets of different sizes are different. So κ′ < κ. ∎

So the hypothesis for all signatures, in all contexts, is

> **(H)** for every finite d and every cardinal there is a d-good cardinal above it.

By (b) it cannot be weakened. A given derivation uses one d.

- *How much is it?* A single inaccessible κ that is d-good for all d is more than enough: the objects below κ are then a model. Even the supremum of the least d-good cardinals, for d = 0, 1, 2, …, is closed under every formation, since each formation of depth d ends below the next d-good cardinal. So (H) does not ask that the bound of C be inaccessible.
- *The condition in §4 of the note* ("every definable closed and unbounded class has an inaccessible member") implies (H): the limits of d-good cardinals form a closed unbounded class. It also gives far more: inaccessibles of every ordinal order, and hyper-inaccessibles. The reason to expect it was that the values could be any function. They are not: a value is a finite expression, so only finitely many steps up occur.
- *Where V lives.* For κ-small families V has at most κ objects and κ-small homs. So it is an object of C as soon as κ is below the bound of C, as §4 now says.

## 4. Compared with induction–recursion

Dybjer and Setzer ([*A finite axiomatization of inductive-recursive definitions*](https://csetzer.github.io/articles/tlca99.pdf)) define a set U with T : U → D, for any type D. Their model uses ZF with choice, one Mahlo cardinal M, and an inaccessible above it. It is used in one place: a normal function θ : M → M, made from the values, has to have an inaccessible fixed point (their Lemma 3 (c)). They say themselves that the model uses much more than is needed, and they expect a proof-theoretic strength between KPM and KPM⁺. Those are statements about an intuitionistic type theory. The cardinals here are for the classical model, so the two are not to be compared as numbers.

| | Induction–recursion | First structures over ⋆ |
|---|---|---|
| Target | any type D, also operators Fam(Set) → Fam(Set) | ⋆ |
| Sources | may use T of earlier arguments, as in Π(x : T a). U | the same: { a, c : El_a → X } |
| Values | any function of the T of the arguments. U does not occur | an expression in the El of the arguments. X does not occur |
| Super universe, universe over a family | yes | yes, V and U(F) |
| Universe operators of every finite order | in one internal hierarchy | each one, by nesting. Not all in one family |
| Closure under *all* operators on families (Mahlo universe) | no | no |

The difference in strength comes from the first row. With operators as a target one can iterate "take the next kind of universe" along an internal ordinal, and this gives the orders of inaccessibility beyond the finite ones. With ⋆ as the only target one can iterate *objects* along any ordinal, but not operations. Theorem 3 (a) says that nothing gets around this. *Do we want more?* I know of no wanted result that uses it. Anthony wrote that there is little leverage in more sizes. So this is a point for the scheme and not a gap.

*When the target is small,* induction–recursion is indexed induction ([Hancock, McBride, Ghani, Malatesta, Altenkirch](https://people.cs.nott.ac.uk/psztxa/publ/tlca13-small-ir.pdf)). Theorem 1 is the same phenomenon: over the object W the scheme is an ordinary signature with a base.

**Is "the value may not mention the carrier" the right condition?** What the proof needs is that every morphism h : (X, El) → (Y, F) gives w ≡ S(h) ; w′. Call such a w *preserved*.
- *Fixed implies preserved,* as fibres of families over Γ do not change along h either.
- *A value with X itself is not preserved,* and the entry has no first structure even in the smallest case. Take a groupoid X with one entry c : ⊤ → X over X. Then (⊤, El_c := ⊤) and (⊤ ⊔ ⊤, F_c := ⊤ ⊔ ⊤, any other fibre) are structures. A first structure would have a morphism to each, so its El_c would be ⊤ and ⊤ ⊔ ⊤.
- *With `fun`, `sum`, ℕ, Core, set truncation and "full" there is no structure at all:* X would contain the set π₀(Core X), which is at least as large as all sets in X. This is the usual paradox.
- *Preserved values that mention X do exist.* If X is full in ⋆, then h is fully faithful, so the homs of X are preserved. But Hom_X(s, t) is the object of maps El_s → El_t, so it is written with El already. Nothing is lost.

So the condition is right: it is the syntactic form of "preserved", and I found no preserved value that it forbids and that cannot be rewritten.

## 5. Sizes

**A universe above a family of universes.** Yes. Let G : (I ▸ ⋆) be a family of universes, with its family E over the total ∫G. Take U(F) for F := G on I together with E on ∫G. Both are families over Γ, so they are legal seeds. By Theorem 3 no further kind of cardinal is needed: one inaccessible above the family is enough.

**Towers do not need V.** §3a gets a family of universes over ℕ from V, which costs an inaccessible limit of inaccessibles. Recursion with objects as values gives it directly:
```
T  :=  μ( X over ⋆, a groupoid;   z : ⊤ → X over A;   s : X → X over  x ↦ El_x ⊔ U(El_x) )              U_n := U(T_n)
```
Here U(A) for an object A means the universe with the one seed A, and its list contains finite limits and coproducts. Then T_n is in U(T_{n+1}), as a pullback of T_{n+1} over a point of ⊤ ⊔ ⊤, and so is the object U_n. So by (lift) there is exactly one map U_n → U_{n+1} over ⋆. The inclusions do not have to be carried along in the recursion. Each step takes one more inaccessible, and by Theorem 2 the tower itself takes none. With an entry lim : (K → X) → X over the sum of the K-many fibres, the same works along well-founded trees with branching K.

*In V,* "F_{n+1} := the total of F_n and U(F_n)" is not precise enough. A seed is a family, and three things have to be in it: F_n on K_n, El on U(F_n), and the object U(F_n) on ⊤. With that and E-1, `next` is a legal entry and the family over ℕ comes out of V as claimed.

**The order.** F ≤ G is reflexive and transitive, and U(F) → U(G) over ⋆ is unique and fully faithful, as §3a says. It is a partial order and not a linear one: U(A) and U(B) need not be comparable, and U(A ⊔ B) is above both. It is an order of closure and not of cardinals: U(A) need not contain an object that is smaller than A.

**"Strictly larger than each of its members"** needs the list. The first full part of ⋆ with the single object ⊤ is ⊤, so it contains itself. This is harmless. With ℕ, `fun`, `sum`, Core and set truncation the claim holds by the proof of Theorem 3 (b): if the object U(F) is in U(G), then κ_F < κ_G. So no family over ℕ has each universe in the one before it.

**Which indices are possible?**

| Wanted | How | Status |
|---|---|---|
| two layers, small and large | U, and an object that contains it, or no more than U | yes |
| one universe for every natural number | the tower T | yes |
| along ordinals or well-founded trees | recursion with a limit entry | yes |
| a partial order, no linear one | seeds are any families | yes, it is the normal case |
| a statement for every size | a variable F in Γ. More generally a variable universe: W with a family, full and with the listed closures | yes, with substitution as the only rule |
| indices in ℚ, or any order with a descent, as *one family* | | impossible in every model above, as κ would descend |
| indices in ℚ *as notation* | a proof names finitely many of them. Declare a finite chain of variable universes, each in the next, in their order. This holds for every such chain | yes, in the surface language. The kernel does not see it |

Kovács asks for the same: levels form a set with a transitive *well-founded* relation ([arXiv:2103.00223](https://arxiv.org/abs/2103.00223), Definition 7). There well-foundedness is an assumption on the parameter. Here it is a fact about the universes one can form, and nobody has to state it.

So the answer to Anthony's question is: *a size is what a universe is asked to contain.* All definable sizes are valid, no others exist, and the exotic orders are possible exactly as far as they are well-founded.

**The refusal of a Mahlo universe.** Checked. A closure under every operation f on families of X needs f as an argument, so X stands in the source of a source. The grammar has no such place, and E-1 and E-2 do not add one. Closure under one *given* operation is possible when its value is an expression. Operators on the families of a fixed U are objects over Γ and may be arguments. The parts of U that are closed under such an operator are first structures over U, and nothing says that they have codes in U. That is the difference from Mahlo.

## 6. §7 of the note, against the researchers' proposals

The comparison is fair after two changes.
- *Closure.* "Here every entry is a term" separates it from F7–F12 of the [inventory](universe-proposals-family-files-2026-12-27.md), but not from F1, which also uses a finite list. Credit it.
- *What is lost against F12.* Its base may be any telescope, for example (A : ⋆, B : ⋆, f : A → B), so it can define classes of maps directly. With base ⋆ one takes the arrows of a full part. I know of no example on the list T1–T12 that needs the difference.

The credit for §3a is right: F12 takes "the names of a previous answer as the next fixed object".

## 7. Open

| | Owner |
|---|---|
| Write in E-1, E-2, El′ as a fixed family inside a value, the replacement of the condition on κ by Theorem 1 and (H), the precise F_{n+1}, and the two changes of §6 | "Design a universe of ω-categories" |
| E-2 as a rule: do two bases need more in (form), and does the check stay decidable? | "Check kernel derivations and decidability" |
| Theorem 1 along diagrams of shape J when the objects over Γ vary | "Design a universe of ω-categories", as in §8 of the note |
| Whether W in place of V also shortens the canonicity row | "Check canonicity of the closure rule", when it reads that row |
