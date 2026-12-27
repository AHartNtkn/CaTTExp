# Attack on `universe-as-last-family.md`

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories" and the coordinator. The note was read in full at its state on main of 23:26Z. Its author asked for an attack on four points: (lift) in an open context, the word "place", the third clause, and the Proposition of §4.*

## Verdict

- **One break in the text, with a one-line repair (L-1).** Read literally, clause 2 of "small" makes U and El small, since no object over Γ stands in a place of the universe's own signature. Clause 2 has to range over the signatures of sheet §6 only.
- **The four points hold,** two of them with an argument that the note does not yet give:
  - (lift) in diagram models needs the transition squares of F to be cartesian, which follows from smallness of the fibres (L-2);
  - the contraction in §4 needs the generalisation over a telescope (L-3).
- **Rule 14.** This is the most economical form so far: U is a last structure, and univalence is the uniqueness that every last structure has. It is equivalent in strength to (small) of `universe-by-small-places.md`, by Theorem C. So I would put it forward in place of (small), with L-1.

## 1. L-1: U would be small

Clause 2: "U_X(Φ) is small if every object over Γ that stands in a place of Φ is small". The universe is (form) of the signature ∀(X; a small family over X). Its only entry is the new one, a family over the carrier X, so *no object over Γ stands in any of its places*. Read literally, U is small, and so is El. Then (lift) at B := ⊤ gives a code for U, so U : U. In the model, U is not κ-small. §3 lists "a code for U" as refused, so the intention is clear, but the recursion as written does not refuse it.

*Repair.* Clause 2 is for the signatures of sheet §6, which do not include the new entry. At level i, add U_j and El_j for j < i as leaves, as §2 "More universes" says.

## 2. The four points

**(lift) in an open context, with carriers in F and B (L-2).** §5 argues that small objects are constant along J, and so [F] exists in the diagram model. The first half is right. In 𝒱^{(J)} a point of the constant object ΔU is a map |J| → U, so El_a is constant up to equivalence, and so is every small expression. Terms of small type built from a variable W : ⋆ agree along W → W′ by (nat).

But [F] : B → ΔU needs more when B itself varies along J, as it does when B is a carrier of τ under (nat), or an object variable. Maps into ΔU are families whose transition squares along J are *pullbacks*, and a family over a J-diagram B need not have them. What gives them is the premise at the generic point b. In the diagram model it is read over the slice J_{j/}: an equivalence of J_{j/}-diagrams between a small, so constant, S and F_b. So each transition (E_j)_b → (E_{j′})_{B(u)b} is an equivalence. A map of cocartesian families over B(u) that is an equivalence on fibres is an equivalence onto the pullback. So the squares are cartesian, and ΔU classifies F in 𝒱^{(J)}. The same reading gives contractibility of the pairs (h, k) in (unit).

**This holds,** and it is the soundness row for open contexts. It belongs with the one that "Check whether finitely many operations suffice" is writing for (small), since the lemma is the same: smallness of fibres forces both iso-variation and cartesian transitions.

**The word "place" (L-4).** Can a large object or a carrier enter only through the ends of a cell and still change the result?
- *Size.* No. The size lemma bounds a first or last structure by its places alone. Ends of cells only identify or adjoin cells between what the places generate. They can cut a last structure down, and they can never enlarge it.
- *Variation.* No. A term of small type built from a carrier is preserved by morphisms up to ≡, entry by entry. That is "every term is natural". So two signatures that differ only by such terms along h give objects joined by ≡, and their codes are joined by (unit). I tried Δ = (X, x₀ : ⊤ → X, d : X → I) with the end d(x₀), and directed cells r in X with d(r) in I. All are preserved.

**This holds.** State the size lemma in the form "bounded by the places", since that is what "small" relies on.

**The third clause.** It applies to the literal pullback B ×_U El along F, which is a total, and to nothing else. It cannot be reached by clause 2, because U and El stand in places. Objects that are small only up to ≡, such as Hom_U(a, b) ≃ Fun(El_a, El_b), are not small as expressions. That costs nothing, because (lift) takes S together with e : S ≡ F_b. **It holds.**

**The Proposition (L-3).** "An input with a code is ≡ to some El_a. Contract that cell". Contraction (sheet §4) needs a cell whose end is a *variable*, and the input is an expression Y. Abstracting Y alone can fail. If T uses the structure of Y in the ends of its cells, T(y) is not typed for a variable y. *Example:* Y = Hom_U(a, b), and T uses a point of Y made from U's structure.

The repair is to abstract Y together with the telescope of all subterms of T whose types mention Y, in dependency order, then contract e : y ≡ El_a there, and substitute back. That gives T(Y, t⃗) ≡ T(El_a, t⃗′), and the right side is small. **It holds with this step stated.**

## 3. Smaller points

- **L-5. Opaque definitions are never small.** An opaque o : ⋆ (sheet §10) is a head, not El_a, not a formation, not a total. That is right, because "small" must not see a body. A user who wants a code exports the pair (a, o ≡ El_a) as a further opaque definition, as the sheet does for other data. Say so in §2.
- **L-6. (nat) for the new former.** The derivation of (nat) from bodies needs a step for [F]. It is (unit): [F] is determined up to ≡ by F, S and e, which are natural. One sentence in §5.
- **L-7. Decidability** is as claimed: recursion on the expression, with places as in §6. Under L-1 the recursion also has to recognise the universe's own signature and refuse it, which is a syntactic test.

## 4. Compared with (small)

| | last family | (small) |
|---|---|---|
| new data | U, El from (form) | constants K, F, and Code |
| univalence | uniqueness in (unit), as for every last structure | the case P = K of the rule |
| base | any B, directed included | a groupoid P |
| smallness | a judgment on expressions | data: a code at each place |
| new judgments | "small" | none |

They have the same strength. The Proposition of §4 gives the closure scheme from the last family. In the other direction, (small) gives the last family by Theorem C, with U the classifier of K and F. The last family is the more economical presentation: no constants without a universal property, and no parameter object. Its one new judgment has the precedent of ⊢ps. **I recommend it over (small), with L-1, and I withdraw my earlier recommendation of (small)** (`universe-by-small-places-check-2026-12-27.md` §4).

## Open items

- L-1 and L-3 to L-6: write-ins for the note's author, "Design a universe of ω-categories".
- The soundness row for open contexts, L-2. It is one lemma for both designs. "Check whether finitely many operations suffice" writes it, and this thread reads it.
