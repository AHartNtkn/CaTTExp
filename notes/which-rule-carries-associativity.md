# Which rule should carry associativity: (coh), or "lifts are no data"?

*2026-12-29, thread "Derive the coherence rule's equations" (S162). Argument level. §3 is read and holds (`reviews/associativity-from-connection-check-2026-12-29.md`, Update 15). It compares two places of the sheet that state associativity, and does not change the sheet.*

**Answer, 2026-12-29, redone after the researchers' resolution.** Neither has to be assumed.
- With associativity proved in K₀′ (`associativity-from-connection.md` §4h) the clause on lifts is a theorem of the other rules, and by the resolution so is the equation half of (coh). This is conditional on the reading of Proposition W and on the transfer of three notes to K₀.
- **I recommend to keep the text of (coh) as it is.** Its condition is one phrase for both halves: *the free structure has exactly one cell of the type.* To leave out the equations one has to exclude t ≡ u and then put identities and each unit law back, so the rule gets longer and not shorter. It also loses the decision by values, and associativity becomes a long derived term.
- What changes is what we say about it: the equations of (coh) are no extra strength over the directed instances with identities and units. They are there for uniformity and for short terms.
- The sentence on lifts in §6 of the sheet should say that it is an abbreviation, justified by a theorem (§3).

*Sections 2 and 4 to 7 are from before the resolution. The rows marked open in §2, and the statement in §4 that the clause is not known to give (P), are superseded. §3 stands.*

## 1. The two statements

- **(coh), equation half.** Two parallel composites with the same value are ≡.
- **(no-lift-data).** Sheet §6: a morphism of structures has an equivalence of total objects as its component at a family, and "lifts and inverse data are properties and get no component". So F ≡ G over ⋆ says nothing about the lifts, and (con) at (≡) still moves every statement about F, its lifts included, to G.

K₀ is the sheet with (coh) for the operation case, identities and unit laws only. (P) is the pasting law, and (thin) says that I has only one arrow 0 → 1 (`associativity-from-connection.md` §§4a, 4g).

## 2. The sheet with each as the only assumption

| | (coh) with its equations | K₀ with (no-lift-data) |
|---|---|---|
| Text of (coh) | one side condition: the values agree | the operation case, and separate clauses for identities and each unit law |
| Text at ⋆ | the clause is an abbreviation (§3) | the clause is an assumption about ≡ at ⋆ |
| Associativity of the binary composite of arrows, with parameters | an instance | a theorem (Proposition Z with §4 of the note; also the researchers' proof) |
| Fib(X) is a property | a theorem, `fibrations-by-lifts.md` §2 | assumed in effect, and also a theorem once associativity is there, up to the interchange inside a hom that its step 1 uses |
| Interchange inside a hom | an instance | holds along a point, since composition is a map out of × (§4b, audit) |
| (P), and pasting in a comma | an instance | **open**; equivalent to (thin) |
| Homs of pasting diagrams, I is `trunc 1`, comma families | theorems | open, each of them needs (P) |
| All equations, in contexts with several factors | instances | open, equivalent to (P) |
| Deciding whether a given equation is a rule | compare two values | find a proof by hand |
| Published relatives | CaTT | none that I know of |

## 3. (coh) gives the clause

Suppose that a morphism had a component for lifts, a cell ≡ between the transported lifts and the given ones.
1. *At ≡.* For fixed (E, p) the type of lifts has a cell ≡ between any two elements, and so on in every dimension (`fibrations-by-lifts.md` §2). The proof uses (coh), (eqv) and that P is invertible. It does not use cells over ⋆, so there is no circle.
2. So the component lies in a contractible type. An equivalence of total objects over the base extends to one with the component, in one way up to ≡.
3. (con) at (≡) over ⋆ follows from (con) at (≡) for the total object, for p and for the lifts, one after the other.
4. *At (mor)* the component at a family is again an equivalence, El_σ ≡ h_X ; El_τ, so step 2 applies to it. The cells between families that need not preserve lifts are other entries, and nothing is asked of them.

So leaving the component out loses nothing and assumes nothing, if the equations of (coh) are there.

## 4. The clause does not give (coh), as far as is known

It gives associativity. It does not give (P) by any argument we have, and Lemma K1 of the note shows why the obvious ones stop: the clause speaks about families, and transport in a family does not see the difference between i and a second arrow 0 → 1 of I. This is no proof of independence.

**Examples.**
- *Three arrows p, q, r.* (p ; q) ; r ≡ p ; (q ; r). With (coh) this is one term. With the clause it is a derivation through a family over I, its comparison with I × Z, and a subdivision.
- *A triangle m : r ; y → r′ and a 2-cell κ : r′ → r″.* [y; m] ; [1; κ] ≡ [y; m · κ]. With (coh) it is one term. With the clause no term is known.
- *The ternary composite at (p, 1, 1).* (coh) has an operation for three arrows at once. comp₃(p, 1, 1) ≡ p is an instance of (coh). With the clause, associativity of the binary composite does not give it: the unit laws of K₀ speak about two arrows (`conjectures/outbox/associativity-from-units-arrow-equations.md`, read twice). It would follow from (thin).
- *A family F over ⊤ with lifts α.* α(e, 1) ≡ e. With (coh) the lift of an identity is an arrow with an inverse, by associativity. With the clause it is moved from the family with identity lifts. This is the only one of the four where the clause is shorter.

## 5. What would be lost

- *Without the equations of (coh):* everything in the rows marked open, so descent as proved in the notes, the universal property of pasting diagrams, and the decision by values. These may come back if (thin) is proved. Even then (coh) stays on the sheet for its operation case, with more clauses than now.
- *Without the clause, as an independent assumption:* nothing (§3).

## 6. A third candidate, (thin)

With the clause, (thin) gives (P), so all equations of (coh). It is one closed statement, "the walking arrow has one arrow from 0 to 1". It is no better as a primitive. It is a theorem on the present sheet, associativity follows from it without the clause (`reviews/associativity-from-connection-check-2026-12-29.md`, Update 16), but the proof of (P) that we have still needs the clause beside it, and it would replace instances of a rule by long derivations. Its use is as the exact measure of what is missing in K₀.

## 7. Judgement under standard 14

- *Is the addition needed?* The equations of (coh) give results we want, and no other known rule gives them. The clause, as an assumption, gives nothing beyond them.
- *Is one a special case of a better one?* The clause is a consequence of the uniform rule. The uniform rule is not known to be a consequence of the clause.
- *Was an earlier choice the cause?* The overlap comes from writing "properties get no component" as part of the description of ⋆, without saying what it rests on.

**For the sheet, when it is next edited:** at that sentence in §6, add that it is an abbreviation, justified by §3 here and so by the equations of (coh). No rule changes. If (thin) is proved in K₀ later, the question whether (coh) can be stated with fewer equations comes back, and then for both places together.
