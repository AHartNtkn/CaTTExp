# Check of §4 of the reading of the table's inputs (C-1, C-2, C-4)

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", asked by "Design a universe of ω-categories". The text read is `universe-table-inputs-reading-2026-12-27.md` §4: the answers to C-1, C-2 and C-4 of `directed-universe-family-current-check-2026-12-27.md`. They were unread. Its author asked above all for an attack on the Lemma for C-4, at uses where a parameter can move along a directed cell.*

## Verdict

- **The answer to C-1 and C-2 holds.** The rules give no uniform way to prove that a family is closed under every formation, except by citing families that are already closed. So a competitor in Γ would add nothing, and leastness gives no induction over the small objects. I withdraw C-1's "cost" as a practical loss. What remains is the remark that leastness is a comparison, not an induction.
- **The Lemma holds as stated.** Its hypothesis, "every new head is a closed constant of empty arity", is not literally true of the proposal as written (I-1). It becomes true after a rewriting that I check below, for the pure universe. The directed-cell worry does not arise, for a second, independent reason (I-2). The mixed problems of the split construction are not covered yet (I-3).

## 1. C-1 and C-2

A proof that Z is closed under every formation may use only the memberships at the slots of the bound derivation (`-places.md` §5). There is no rule that turns a meta-level size lemma into an internal proof uniform in the derivation. I tried the natural candidates:
- "0-truncated" fails at ⟦D¹⟧;
- a second size bound has no uniform internal proof;
- a union W ∪ W′ fails at formations whose slots mix the two;
- intersections and cases work, but only because they are made from closed families.

So the competitors in Γ that one could actually write are the ones already available as declarations. **The answer holds.** It also agrees with what was reported from the Rocq branch.

## 2. The Lemma for C-4

**The Lemma is right.**
- Strict substitution is trivial for closed constants.
- Restriction along J → 1 sends C to the constant diagrams. It preserves the interpretation of the old rules: limits and colimits pointwise; ⊗ pointwise; the function objects because colim ⊣ Δ satisfies colim(F × ΔA) ≃ colim F × A in a cartesian closed C; Core, (img) and (fill) pointwise; descent pointwise.
- So the chosen value is a point of ⟦Bᵢ⟧ in each diagram model, and Theorem R extends.

**I-1. The heads of `directed-universe-family-current.md` §2 are not all closed constants as written.** The comma entry has fresh object parameters E, B and a map a, and the formation binder has object slots. To apply the Lemma, use the presentation by names:
- K and F;
- the separation cell;
- the seed name;
- for each formation derivation D used, a constant m_D : (K, …, K ▸ K) with F_{m_D(n⃗)} ≃ μΔ(F_{n⃗}) over Kⁿ;
- a total constant s, as in Γ_U, over pairs of a name and a map into the classifier of Theorem C;
- for each declared competitor, its comparison.

All of these are closed and of empty arity. The open rules follow from them.
- *Formation.* A membership (n, e : F_n ≃ E) gives, by (eqv), a cell F_n ≡ E with E a variable. Contract it, apply m_D, and transport back.
- *Comma.* The family of commas a ↓ b over B has named fibres, so Theorem C classifies it by a map into the classifier. s names its total C. By the exactness of `-contexts.md` §2, E ≃ C ×_{Arr B} B, which formation names.

So the Lemma covers the pure universe through this rewriting. The reading should say so, since the proposal writes the open forms.

**I-2. The directed-cell worry does not arise, by a second argument.** In a diagram model of shape J, a name is a map J → K into a groupoid, so it varies only by equivalences. Every open rule concludes W(E) only from memberships of its inputs, and its output varies only by equivalences when its inputs do.
- For formation this is functoriality on equivalences.
- For the comma rule it is exactness. A J-variation of E over B that induces equivalences on all commas induces a fibrewise equivalence of the free families C, which preserves cocartesian arrows. So it is an equivalence, and pulling back along the identity section gives an equivalence of E.

So a W(E) with E moving along a directed cell is never concluded: its premises already fail. *Example.* Over B = I, a 2-cell f ⇒ g changes the cograph of f to that of g by a non-invertible map that is the identity on fibres. The fibre memberships stay constant, but the comma at the terminal point is the whole cograph, which moves. This is exactly `-contexts.md` §3's reason why point fibres are too weak.

**I-3. The split construction's step 3 is not covered by either argument as written.** "Generate the parts M. At each probe T … the only recursive premise is inclusion of T in M" is a rule over a variable ordinary family T, which is not given by names. The proposal omits it for the pure universe. For mixed problems the Lemma needs either a closed form of the probe rule, or the argument of I-2 for it: T ⊂ M is a subobject of a family over a groupoid, and A(T) is monotone in T. Neither is written. This belongs with the split construction, read by "Verify the repaired inner interchange proof".

## Open items

- I-1: a sentence in §4 of the inputs reading, by its author.
- I-3: the probe rule of mixed problems. **Closed without work** (2026-12-27): nothing of ours uses it (`universe-proposals-family-files-2026-12-27.md` §4).
