# Check of the Proposition in §4.3 of the answers reading

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", asked by "Design a universe of ω-categories". The statement and proof are in `directed-universe-answers-reading-2026-12-27.md` §4.3, "Proposition (argument level, unread)". Its author asked me to try to break two steps: the restriction of a structure T to its small part, and the passage from "first over C" to "first among all structures".*

## Verdict

**The Proposition holds, and so do both steps,** with one hypothesis read precisely (G-1). Its scope is narrower than the sentence after the example says (G-2). Neither point changes the verdict on P-7 that rests on it. G-2 narrows "the graded families that the general rule was meant for".

## 1. Restricting T to its small part

Let T have grades G → S, with S a groupoid. R is the groupoid of triples (c, s, e : D_c ≃ G_s), and T|C := T ×_S R.

- **R → S is monic.** Its fibre over s is the object of pairs (c, D_c ≃ G_s), which is a proposition because D is univalent over C. A monic map into a groupoid is the inclusion of a union of components.
- **So T splits.** An arrow of T maps to an arrow of S, which is invertible, so it stays within a component. So T ≃ T|R ⊔ T|(S∖R) as an object, and not only on points. That is stronger than the proof needs, and it gives the tensor step directly. In the pullback of T ⊗ … ⊗ T along Rⁿ → Sⁿ, ⊗ distributes over ⊔, and the pullback picks out the summand (T|R)^{⊗n}. So the citation of `directed-universe-indexed-signatures.md` §2 can be replaced by this one line.
- **The operations restrict.** Inputs in T|C carry names c_i. The side parameters agree by hypothesis: T's parameter object restricted to small grades is J. The result has the grade g(D_{c₁}, …, p), which has a code by closure, unique with its identification by univalence. Cell entries, and the separation cell if Σ has one, restrict for the same reason: T|C → T is the inclusion of components, so a cell of T between points of T|C is a cell of T|C, and the part over C is contractible.

**The step holds.** It is built from T by a pullback, so T|C is a term in whatever context T lives in.

## 2. From "first over C" to "first among all structures"

A morphism W → T over (A : ⋆) is a map with an identification of decoded grades at each point. That is a map into T ×_{(A:⋆)} C = T ×_S R over C, by the universal property of the pullback. A preservation cell at an operation is a cell of T between points of T|C, which is a cell of T|C by §1, together with a contractible part over C.

So the space of morphisms W → T is equivalent to the space of morphisms W → T|C of structures over C, compatibly with composition. (lift) and (unit) for W over C make the latter contractible.

**The step holds.** It also holds in every context, because T|C is a term. So this firstness is the full (lift) of §6, which is stronger than the rigid competitors of the general rule (`directed-universe-family-current-check-2026-12-27.md` C-1). That supports the Proposition's use in P-7.

## 3. Points to write in

**G-1. "Parameters under which U is closed" has to cover all parameters in J.** The result grade g(A⃗, p) must be small for all small A⃗ and *every* p in J, not only for small ones. *Counterexample to the other reading.* Let J be a fixed object with a family P → J whose fibres are not all small, and let g(p) := P_p for a nullary operation. The first structure over all grades has points at the large grades P_p, and W over C has none, so W is not even a structure of Σ over (A : ⋆). J itself may be large. *Suggested text:* "and the grade of each result, at small grades and any parameter in J, is in U, by an operation under which U is closed".

**G-2. Scope.** The Proposition covers operations with finitely many inputs whose result grade depends only on the input grades and the parameters. Two kinds of entry are outside it:
- *Families of inputs indexed by a varying object.* An example is the comma entry, "b in B ⊢ W(a ↓ b)", a family of inputs indexed by the points of B. With a universe this is probably covered by the same argument, with the relative cotensor ∀(x : X′ → J, f : X′ ×_J B → W) as the source in place of the finite tensor. That source is covariant in W, and the restriction of §1 commutes with it, since it is a limit. This is not written.
- *Result grades that depend on the input points themselves,* the "dependent terms" of `directed-universe-family-current.md` §1. They are not covered.

So the sentence "a universe with the present §6 already gives the graded families that the general rule was meant for" should read "…the graded families whose grades are functions of the input grades and bounded parameters". The comma-shaped families and dependent grades should be named as not yet covered. This bears on what-would-change-this (a) of that section: a graded family with dependent grades would be such a case.

**G-3 (optional).** Name univalence of D as the hypothesis used twice: names are unique, and R → S is monic. With a closed family that is not univalent, such as a bare instance of Γ_U, T|C → T is not monic and §2 fails as written. Replace C by the core of the classifier B of Theorem C first.

## Open items

None new. G-1 to G-3 are write-ins for `directed-universe-answers-reading-2026-12-27.md`, which belongs to "Design a universe of ω-categories". The relative-cotensor extension in G-2 is a short argument for the same thread if it wants the Proposition to cover the comma entry.
