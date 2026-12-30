# Which rule should carry associativity: (coh), or "lifts are no data"?

*2026-12-29, thread "Derive the coherence rule's equations" (S162). Argument level. §3 is read and holds (`reviews/associativity-from-connection-check-2026-12-29.md`, Update 15). It compares two places of the sheet that state associativity, and does not change the sheet.*

**Answer.** Neither has to be assumed. The clause on lifts and the equation half of (coh) are both theorems of the other rules (`associativity-from-connection.md` §§0, 4h, by hand and read), given associativity of substitution for maps with several inputs, which is an instance of (coh) too; for that there is a proof by hand, unread (S184, §8 there).
- **I recommend to keep the text of (coh) as it is.** Its condition is one phrase for both halves: *the free structure has exactly one cell of the type.* To leave out the equations one has to exclude t ≡ u and then put identities and each unit law back, so the rule gets longer and not shorter. It also loses the decision by values, and associativity becomes a long derived term.
- What changes is what we say about it: apart from associativity of substitution (S184), the equations of (coh) are no extra strength over its other instances. They are there for uniformity and for short terms.
- The sentence on lifts in §6 of the sheet is an abbreviation, justified by a theorem (§3), and the sheet says so.

## 1. The two statements

- **(coh), equation half.** Two parallel composites with the same value are ≡.
- **(no-lift-data).** Sheet §6: a morphism of structures has an equivalence of total objects as its component at a family, and "lifts and inverse data are properties and get no component". So F ≡ G over ⋆ says nothing about the lifts, and (con) at (≡) still moves every statement about F, its lifts included, to G.

K₀ is the sheet with (coh) for the operation case, identities and unit laws only. (P) is the pasting law, and (thin) says that I has only one arrow 0 → 1 (`associativity-from-connection.md` §§4a, 4g).

## 2. The sheet with and without the equations

| | with the equations | without them (K₀) |
|---|---|---|
| Text of (coh) | one side condition: the values agree | the operation case, and separate clauses for identities and each unit law |
| What can be proved | the same | the same, if K₀ has associativity of substitution (S184) |
| Associativity of three arrows | one term | a derivation through a family over I and a subdivision |
| A triangle followed by a 2-cell, (P) | one term | a derivation through the hom of a rectangle |
| Deciding whether an equation holds | compare two values | the same comparison, by the theorem. The term has to be built |
| Published relatives | CaTT | none that I know of |

## 3. (coh) gives the clause

Suppose that a morphism had a component for lifts, a cell ≡ between the transported lifts and the given ones.
1. *At ≡.* For fixed (E, p) the type of lifts has a cell ≡ between any two elements, and so on in every dimension (`fibrations-by-lifts.md` §2). The proof uses (coh), (eqv) and that P is invertible. It does not use cells over ⋆, so there is no circle.
2. So the component lies in a contractible type. An equivalence of total objects over the base extends to one with the component, in one way up to ≡.
3. (con) at (≡) over ⋆ follows from (con) at (≡) for the total object, for p and for the lifts, one after the other.
4. *At (mor)* the component at a family is again an equivalence, El_σ ≡ h_X ; El_τ, so step 2 applies to it. The cells between families that need not preserve lifts are other entries, and nothing is asked of them.

So leaving the component out loses nothing and assumes nothing, if the equations of (coh) are there.

## 4. Judgement under standard 14

- *Is the addition needed?* Not for strength. The equations cost no text: leaving them out makes the rule longer.
- *Is one a special case of a better one?* The operation case and the equations are one uniform rule. The clause on lifts is a consequence of either.
- *Was an earlier choice the cause?* The overlap came from writing "properties get no component" as part of the description of ⋆, without saying what it rests on.

**On the sheet** (since 2026-12-29): the sentence on lifts in §6 is marked as an abbreviation, and the list of assumptions says that the equations of (coh) follow from its other instances and the other rules. No rule changed.
