# A universe as the last object with a small family

*2026-12-27, ledger S139. Thread "Design a universe of ω-categories". A design, argument level, **attacked once** by "Check kernel derivations and decidability" (`reviews/universe-as-last-family-check-2026-12-27.md`), whose points L-1 to L-6 are written in. No rule is adopted. It uses the researchers' proofs (`conjectures/outbox/directed-universe-*.md`) and none of their rules. What their rules were and why they were needed: `reviews/directed-universe-answers-reading-2026-12-27.md` §4.*

> **A more general form** is `structures-over-the-sort.md`: there a universe is an example of a first structure and not a rule. This note is kept as the rule it is compared with.

## 0. Outcome

1. **What went wrong in every earlier form.** The kernel has one sort ⋆ of objects, and nothing in an expression says how big the object is. So each proposal had to *recognise* small objects, with codes for the inputs of a formation, a second grammar, temporary names, or a clause that ranges over derivations. That is where the ugliness comes from.
2. **The design.** *Small* is read off an expression, as Γ ⊢ps is. Then the universe is the last object X with a small family over X. It has the rules (form), (lift), (unit), (unit-β) of a last structure, and nothing else.
3. **Closure is not a clause.** A formation from small objects is a small expression, so (lift) gives its code.
4. **What is new** is one kind of entry in a last signature, "a small family over X", and the judgment that says "small". The strength is an inaccessible cardinal, as for every closed universe of this kind.

## 1. Why a family is an entry of a last signature

A signature is last if its entries can be glued over colimits (sheet §6, *Reason*). A family over X has this property. That is descent, assumption 11. So "F is a family over X" belongs among the entries that start from X. It was left out because, without a bound on size, there is no last object with a family.

The preservation cell is the usual one. A morphism h : σ → τ preserves an entry e when σ_e and h ; τ_e agree by a cell of type ≡. For a family this reads F ≡ h\*F′ over X, so the square of total objects is a pullback. This answers O2 of the prompt: the universe is not last for arbitrary squares, and it is last for the morphisms that the sheet's own definition gives.

## 2. The rules

**Small.** Γ ⊢ A small is defined by recursion on the expression A:
```
El_a := a*El             for a : ⊤ → U                      is small
U_X(Φ)                   if Φ is a signature of sheet §6 and every object over Γ in a place of Φ is small
F*El                     for F : B → U with B small          is small      (and F*El⁻ for F : B → Uᵒᵖ, see §8)
```
*Place* has the meaning of sheet §6: the sources and targets of the entries, the objects beside a carrier, the base of a carrier, N and P in X.N, and the same inside nested signatures. The terms at the ends of cells are not inspected. A variable X : ⋆ is not small. U and El are not small either: their signature is not one of sheet §6, because its entry is a family. Without this condition the second clause would make U small, since no object stands in a place of its signature. An opaque definition (sheet §10) is not small, because the test must not look at its body. Whoever wants a code for one exports the code and the decoding as a further opaque definition. The test needs no search and no evidence, and it is stable under substitution.

**The universe.**
```
(form)     U : ⋆,    El : Fib(U)
(lift)     F : Fib(B),    b : ⊤ → B ⊢ S small,   e : S ≡ F_b      ⟹    [F] : B → U,     υ_F : [F]*El ≡ F  over B
(unit)     F, S, e as in (lift),  C a type over Γ, h : B → U, k : h*El ≡ F
           p : C[[F], υ_F]                                         ⟹    p⦃h, k⦄ : C      for every such h, k
(unit-β)   the same C and p                                        ⟹    p⦃[F], υ_F⦄ ≡ p
```
F ≡ F′ over B stands for an equivalence of the total objects over B. S may mention b. This is ∀(X; F a small family over X), written out.

**More universes.** U₀, U₁, … have numbers written in the syntax. U_j and what is j-small are i-small for j < i. One universe is enough for most uses.

## 3. Examples

- **ℕ.** Its signature has no object over Γ in it, so ℕ is small. With B := ⊤, (lift) gives ⌜ℕ⌝ : ⊤ → U with El_⌜ℕ⌝ ≡ ℕ.
- **Function objects.** Over B := Core(U) × Core(U) take the family with fibre Fun(El_a, El_b). At a point (a, b) this is a last structure whose places are El_a and El_b, so it is small. (lift) gives fun : Core(U) × Core(U) → U.
- **Recursion.** ℕ has a map t : ℕ → Core(U) with t(0) ≡ ⌜ℕ⌝ and t(n+1) ≡ fun(t n, t n). So there is an object with fibres ℕ, Fun(ℕ, ℕ), and so on. The kernel cannot form this family now.
- **An arrow of U.** Let f : A → A′ be a map of small objects. Descent at → glues them to a family over I. Its fibre at a point b is a last structure on I and the glued object, which are small. So f gives an arrow ⌜A⌝ → ⌜A′⌝ of U.
- **Presheaves** on a small C are Fun(Cᵒᵖ, U). Sets are the full sub-object of U on the 0-truncated members.
- **Refused:** a code for a variable X : ⋆, and a code for the cells x ≡ x′ of a variable X, since X stands in a place there. Also a code for U.

## 4. What is derived

- **Univalence.** Two maps a, a′ : ⊤ → U with El_a ≡ El_a′ are joined, by (unit) at B := ⊤.
- **Membership is a property.** By (unit) two codes of a family are joined, with their decodings. So the object of codes of F over Core(B) is monic over Core(B), and it is enough to have codes on a cover of B. For a family glued from two pieces, codes on the pieces give one on the whole. No temporary names are needed.
- **The arrows of U are the functors.** An arrow is a map I → U, so a family over I with small fibres, so a functor between its ends by descent at →. With a parameter Y one uses ΣY in the same way. The proof is in `conjectures/outbox/directed-universe-answer.md` ("Which classifier?"). So U is the classifier of its own family over Core(U), and `directed-classifier.md` applies.
- **The twelve tests** follow from this, by the proofs in `directed-universe-tests.md` and `-extensions.md`, which use classification and closure only.
- **Descent for small families over a pseudo pushout.** Classify the pieces, join the two maps over the overlap by (unit), and map out of the pushout. That the pulled-back family is the glued one is (universal), which does not use descent. So for small families the case ≡ of assumption 11 follows. The case → does not, since the arrows of U were found with it.

> **Proposition.** Suppose the rule is used at closed B, F, S, e. Then it gives the declaration scheme of `directed-universe-closure.md` with K := Core(U).

*Proof.* Let B → P and q : A → B be as there. An input with a code is ≡ to some El_a. Contract that cell, and the presentation of B_x becomes a small expression. (Other terms in the presentation can have types that mention the input. They are first replaced by variables, in the order of their dependency, together with the input. Then the cell is contracted, and the terms are put back, moved along it.) So does that of A_y. By (lift) q has a code [q] : B → U. The fibre of A → P at x is the total of q over B_x, so it is ≡ to a pullback of El along a map from a small object, which is small by the third clause. (lift) over P gives the code, and (unit) makes the object of codes monic over P. So it is equivalent to P. ∎

## 5. The known obstacles

- **O1, codes against (nat).** (nat) puts a variable structure τ on carriers B : ⋆. These are not small, so no code can be formed from them. A hypothesis that makes a carrier small has to be maps between X and El_a that are inverse to each other. A morphism preserves them, so it is an equivalence, and then (nat) says nothing false.
  *In a model of diagrams of shape J:* small objects are constant along J up to equivalence. Points of a fixed object are constant there, by (nat) at a fixed target. A formation whose places are constant is constant. So [F] exists in this model. Written out in `universe-as-last-family-canonicity.md` §2, for carriers in B and F and for F of any variance.
  *In the syntax,* (nat) for terms with [F] in them can be proved from (unit), since [F] is determined up to ≡ by data that are natural.
- **The proposition Im(Core(W) → ⊤) for a variable W** (`directed-universe-last-gluing.md` §1) broke an earlier rule. Here it is refused, since W stands in a place.
- **The closed numeral that is 0 in one model and 1 in another** (`directed-universe-last-diagonal.md`) needs an admission test with a negation in it. "Small" has none.
- **Many arrows with small fibres.** An object with two points and a large set of arrows between them has point fibres over I, and is not small. It is not a family over I, so (lift) does not apply, and the third clause is about families.
- **Two copies of every code.** This is excluded by (unit), as uniqueness is for every last structure. The rules with images were needed only because they allowed it.

## 6. Soundness, decidability, canonicity

- *Soundness.* Let κ be an uncountable inaccessible cardinal, and U the classifier of the κ-small ω-categories. Small expressions denote κ-small objects: for formations this is the size lemma (`reviews/universe-table-inputs-reading-2026-12-27.md` §2), and for the third clause it is the regularity of κ. Then (lift) and (unit) are the classification theorem. Regularity is used in the third clause only.
- *Decidability.* The test for "small" is a recursion on the expression, and the other premises are typing. Types stay unique, because "small" is not part of a type.
- *Canonicity.* Written out in `universe-as-last-family-canonicity.md` (unread). For closed instances the proof is short: a glued code is a triple (a closed code, a small object, a comparison), and a glued family with small fibres is a map into these triples. For instances with variables one step goes from a generic point to the whole base, and (lift) gives that step itself. The translation of terms into families over a groupoid (`directed-universe-dependent.md`) is not needed. It rests on the inputs of our canonicity theorem (S107).

## 7. What is still unattractive

1. **"Small" is a second judgment about objects.** It is cheap and has a precedent in Γ ⊢ps, but it is new.
2. **Its third clause is separate.** Totals of small families are not given by the second clause, because U and El stand in places of the pullback. It is where the inaccessible cardinal comes from. If a place may hold a family and not only an object, the second clause covers it (`families-as-maps-to-the-sort.md` §4, unread).
3. **The premise of (lift) speaks of a generic point b.** The sheet avoids such premises. With it the rule contains a test at generic points: a property that holds at a generic point of a groupoid holds over the groupoid (`universe-as-last-family-canonicity.md`, Lemma 4). Some step of this kind is needed: there is a model in which every Fun(El_a, El_b) has a code and there is no map (a, b) ↦ fun(a, b) (`reviews/universe-open-rules-canonicity-2026-12-27.md` §2).
4. **A family is a new kind of entry,** and it is used in one signature only. It can be read as an ordinary last entry whose target is ⋆. In the same reading descent is (lift) for first structures at the target ⋆ (`families-as-maps-to-the-sort.md`, unread).
5. **The numbering of universes** is external.

## 8. Compared with two other suggestions

**`universe-by-small-places.md`** (thread "Check whether finitely many operations suffice") was written at the same time. It reaches the same condition: if a small object stands at every place of a signature, the result is small. It explains by the sheaf model why "closed under formation" was needed only for a *least* universe. It keeps constants K and F, and its rule says that a family over a closed groupoid P has exactly one classifying map to K. It proves this equivalent to unique classification, so by the Proposition of §4 the rule here gives its rule. I read its Propositions 1 and 2, and they hold. What is added here is the form: U is a last structure like any other. So K, F, the object of codes and the groupoid P are not in the rule, and B may be directed. "Small" is also read off the expression, without a code at each place.

The list of the proposals in the `family` files ends with the same lead (`reviews/universe-proposals-family-files-2026-12-27.md` §2.1): closure as a second conclusion of (form).

**Two open rules for "Small".**

`reviews/universe-rule-design-suggestions-2026-12-27.md` also came to a similar place: rules in open contexts, no parameter object, and the places of a signature read off as (form) reads them. It keeps a family F → K, makes Small(X) a proposition of the theory (X merely occurs in F), and has two rules, for formations and for totals.
- *For it:* no new judgment. Smallness is a term.
- *Against it:* it needs the image, and three constants without a universal property. And its rules give Small(Fun(D_a, D_b)) at a generic pair of points a, b. That is not yet a map C × C → C, since the kernel has no abstraction over a generic point. (lift) here is what makes that step.

All three have a separate line for totals. A signature form that takes a family over a small base as a place would remove it.

*Kan extensions* need homs of diagrams (P1) and weighted colimits (P2) (`kan-extensions-with-a-universe.md`). P1 is a last structure on small objects, so this rule gives it. P2 follows from closure when the homs of the index category are groupoids. For all index categories there is Theorem 9 of that note, which is read. Both derivations use totals of *contravariant* families over a small B, and no closure under opposites. So the third clause of "small" has to be read for both variances: El⁻ → Uᵒᵖ is the contravariant family that U determines (`second-variance-from-the-first.md` §3), and its pullback along F : B → Uᵒᵖ is small if B is. The size argument is the same, a small sum of small fibres. If the evidence for the fibres is displayed, this case is derived, since the fibre of El⁻ at c is El_c (`reviews/families-as-maps-to-the-sort-check-2026-12-27.md` §3).

## 9. Open

| | Owner |
|---|---|
| Reading of `universe-as-last-family-canonicity.md` | "Check canonicity of the closure rule" |
| Reading of `families-as-maps-to-the-sort.md` | "Check kernel derivations and decidability" |
