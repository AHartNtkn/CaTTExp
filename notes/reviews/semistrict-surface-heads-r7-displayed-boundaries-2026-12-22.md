# Reading of r7 with displayed boundaries

2026-12-22. Read: the parts of `archive/conjectures/retired/semistrict-surface-heads-r7.md` changed by PRs 2080 and 2083, and what they depend on. The reviewer suggested the repair (D), so this is not an independent judgment of it.

**Verdict: ready to send with the fixes below, which are applied.** The repair (D) stops both known examples, and I found no erasure that survives it. The display lemma was wrong as stated, and the paragraph on further rules let in rules that refute Q1 trivially.

## 1. The display lemma claimed too much

It said: if s[δ′] is a T-expression, then s[δ′] = s[δ‴] for some δ‴ : Π typed in T.

- **It is equivalent to Q1.** Let A be a T-type with an inhabitant t in T_≈. Take Π = (…, z : A), δ′ = (…, t) and s = ⊤, which does not mention z. The lemma would give a T-inhabitant of A.
- **It is false for a bare variable.** For s = a over (i, k, u, a : u ⇒ u), s[δ′] is the unitor a₀, a T-term. No T-typed δ‴ gives it, since its faces are never identical. A term that is not an argument displays nothing.

The corrected lemma is about a type B, and says that the components of δ′ that B mentions are typed in T, with marks forgotten. The proof given supports this much. The components B does not mention are left to an induction, as a case of Q1 for telescopes.

## 2. Further rules needed a condition

Only pure mark rules were forbidden to inspect how terms are written. A rigid former was not. Let h take a cell r : p ⇒ q that is an identity coherence, and conclude ⊤ → o[p, q]. It is sound. In T it needs p and q identical. In T_≈ it applies to 1_f at the type f ⇒ f ; 1, so ⊤ → o[f, f ; 1] is inhabited there only. Displaying the boundary of r does not help, because its boundary is the correct one for the goal. This is the first pitfall of item 9. The condition now covers all three kinds, together with the condition that result types are templates.

Two sentences about mark rules had also moved into this paragraph, where "It" had no referent. They are back in their place.

## 3. Attempts to find another erasure

| Where a type could be hidden | Result |
|---|---|
| Bodies of BREP, FULL and SUB | displayed under (D) |
| Arguments of coherences and opaque definitions | the type of each entry is determined by the earlier entries, which are written |
| Cells inside evidence, for instance l and r in evidence for `inv` | the convention mentioned formers only; now it names evidence too |
| inst(e, δ) | δ is written in full |
| The leaf "t is `inv`" | records no derivation, but it is a judgment about t, which is displayed |
| A parameter that the conclusion does not mention | not an erasure of the kind above: its type, over the visible part, must be inhabited in T, which is Q1 again |
| A hidden parameter z with a second one of type ⊤ → o[…, z, …] | the display of z inside o is compared literally, so a value typed at f ⇒ f does not serve for f ; 1 ⇒ f |

This is a search by hand, not a proof. Q1 stays open. The last two rows are where I would look next: they need the induction to replace a whole hidden telescope at once, with rigid formers in its types.
