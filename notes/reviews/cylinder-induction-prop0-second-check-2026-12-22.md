# Second check of `cylinder-induction.md` §1.1, Lemma 0 and Proposition 0 (S89(h), S89(i))

*Thread "Build comparison cells for closed binders", 2026-12-22. Version checked: main after PR 2313. This is the replacement proof, which carries the last entry back. It also covers entries marked by a user scheme. Argument level.*

**Verdict: CORRECT.** Lemma 0 and Proposition 0 hold as written, at entries marked by a user scheme too. So S89(i) can close. The proof uses neither Theorem 5 nor Lemmas 3 and 4, and the induction on the number of entries has no circle. There are four small points to make explicit (R1–R4), and none of them is a gap.

## Lemma 0

- **(1)–(3).** Each is one use of the rule. The base values are κ_d ; θ ; κ_{d′}⁻ for (1), the identity for (2), and κ together with (2) at θ ∗ 1 ~ θ for (3). The cell telescopes have n entries, as Lemma 0 assumes. Their marked entries carry comparisons, and the spec has those at every level (§3.9: "q ≈_Θ q′, with refl").
- **(4).** I checked the types in turn.
  - c̄ : y ⇝ δ has base 1. ρ := κ⁻ : c ⇛ c ∗ 1.
  - σ : 1 ⇛ 1 ∗ 1 ⇛ 1 ∗ c̄₁ is a cell between cylinders δ ⇝ δ.
  - ε : c ∗ c̄ ⇛ 1 has, at (δ, 1), the type 1 ∗ c̄₁ ⇛ 1. That is exactly the type of σ⁻, so the base is well typed, comparison parts included.
  - S = M_ε ∘ T″_{c̄} ∘ M_ρ goes from A[y, c] to A[δ, 1].
  - At the base, T″_{c̄₁} ~ M_{1∗κ⁻} by the rule on the fixed-end telescope of pairs (u, θ : 1 ⇛ u), which has n entries. (3) twice then gives M_{σ∗ε₁}. Then σ ∗ ε₁ ~ σ ∗ σ⁻ ~ 1.
  - Choosing ε's base as σ⁻ is what avoids comparing a coherence with 1, as the note says.
- **(5).** S is a composite of moves, so it has a left inverse R, by (4) for each move and (1) to pass ~ through. The chain T(S y) ~ R(S(T(S y))) ~ R(S y) ~ y is right.

**R1.** ~ is used symmetrically and transitively, also at comparisons: in (1)'s base value, in (5)'s chain, and in Proposition 0 step 5. Say that comparisons are reversed and composed by the rule, as §6 does for (DES).

**R2.** In (4), σ ∗ ε₁ ~ σ ∗ σ⁻ is the action of the term σ ∗ – on κ : ε₁ ⇛ σ⁻. Then σ ∗ σ⁻ ~ 1 needs the cancellation for the composite ∗ that the rule defines. One line suffices: (DES) as derived in §6 is for that ∗, or ∗ ~ the kernel's composite, by the rule on the second argument.

## Proposition 0

- **Step 1.** X^p is the rule for Π₀ applied to the family "values of the last entry over (δ″, c₀ ∗ p)". Its base value is M_ρ(X) for that family. q is carried as part of the value and is never taken apart. Right.
- **Step 2.** A move along κ : c₀ ∗ 1 ⇛ c₀, with the last entry carried, lands at X^1 carried along κ. That value is joined to X by step 1's κ and by Lemma 0(3), (2) for Π₀.
  - **R3.** A joining between two values of the last entry is a point of the one-entry telescope for x, with e and its comparison. After that it is a point of the fixed-end telescope one level up for (c_x, q). So the "moves of the last entry alone" are two one-entry moves, the second at a comparison entry. Say this, because it is where the one-entry rule at comparison entries, one level up, is used.
- **Step 3.** (δ₀, c̄₀) is a point of Π₀'s telescope based at δ′₀. Carrying X^{c̄₀} along ε₀ gives X° over (δ₀, 1). (x°, c_x°, q°) is then a point of E_a in the cylinder-over-1 form, which is why the rule must be stated with c over 1 at marked entries.
  - **R4.** If X° is *defined* as the carried value, then "followed by its last entry's correction" is not needed. If it is not, name the correction.
- **Step 4.** The family A[Z(p)] over Π₀'s generic point is well formed, and Lemma 0(5) gives the return from A[Z(c̄₀)].
- **Step 5.** At (δ, 1), t(–) is a substituted composite P of moves. S, built from the S_i of Lemma 0(5) in reverse order, does not depend on d, so P(S d) ~ d and ind(A; d) := t(S d) has κ. Right.
- **Step 6.** Each move preserves marks: by the one-entry mark clause, and for Π₀ by induction. The joining cells are `inv` by (OP-inv).

## Consequence

- The rule for one entry, stated with a cylinder over 1 and with comparisons at marked entries and at comparison entries at every level, gives the rule for every telescope.
- So the spec can state the rule at one entry only, and treat the telescope form as derived also for telescopes with user-scheme entries.
- The Rocq encoding (PR 2279) uses the form with a cell c : a → b. That form reaches telescopes *without* such entries, by the note's reduction. Marked entries need the cylinder-over-1 form in Rocq too.
