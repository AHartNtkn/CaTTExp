# Reading of §4d of `truth-values-without-a-universe.md`: Proposition 12 and the further routes

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request (S125-R). Proposition 12 answers L-2 of `truth-values-length-and-null-quotients-reading-2026-12-23.md`, and the second-round prompt r2 uses it. Argument level.*

## Verdict

**Proposition 12 holds.** The long stages, and the failure along trees, carry over to 𝓛 × Sh(C), where WLPO is false. So they occur where Bool is null, and r2 may use it. One step needs a paragraph (P-1). The four remarks on the kernel's extra strength are sound as heuristics, and none of them claims a proof.

## Proposition 12

- **Maps.** π* and x_p* are inverse images, with x_p* π* ≅ 1 because π x_p = 1. They preserve finite limits, ℕ, covers, images and unions of sequences. ✓
- **Stages.** Read "φ is in stage θ" as a property of a sub-object φ of an object P, that is, a map P → X_θ. Then f* preserves it by induction on θ, for any inverse image f*:
  - at θ = 0, complemented sub-objects are preserved;
  - at θ + 1, a cover, a sub-object of U × ℕ in stage θ, and its image are all preserved;
  - at a limit, a cover by pieces in earlier stages is preserved.

  Strictness follows from x_p* π* ≅ 1. ✓
- **Trees.** I checked that f_*((X)^{f*ℕ}) ≅ (f_*X)^ℕ by adjunction, so f_*T′ is a tree algebra, and initiality gives the maps π*T → T′ and x_p*T′ → T. The step "compatible with the stages as before" is correct, but it is not the same induction as for the stages. **P-1:** it is a W-induction in the *source* topos, on the predicate "every φ in X_t goes into the stage of h(t)". That predicate is written with the comparison Ω → f_*Ω′ that classifies f*(true). The node step uses only that f* preserves covers and countable unions. One paragraph should say this. The two uses are:
  - π*a_n in the union, by induction in 𝓛;
  - x_p* of a member of the union, by induction in 𝓛′.

  x_p*(⋁π*a_n) = ⋁a_n then gives the contradiction. ✓
- **WLPO is false.**
  - The basic objects A × V generate 𝓛 × Sh(C), so it is enough to refute WLPO over a nonzero A × V.
  - Shells around p ∈ V, with s the indicator of the even shells, give [[s = 0]] = Z (the odd shells) and [[¬ s = 0]] = Z′ (the even shells), with p in neither.
  - 𝓛′ → Sh(C) is open: every Grothendieck topos is open over Set in a classical metatheory, and open maps are stable under pullback. So its inverse image preserves ∀ and ¬, and the truth values over A × V are A × (Z ∩ V) and A × (Z′ ∩ V).
  - If they covered A × V, then x_p* would give A = 0.

  ✓ Any point p of V works, so "a dense set" is more than is needed.
- **The conclusion.** Bool is W-null and J-null in 𝓛′ by Theorem 8.1. So the lower bounds on length hold where Bool is null, and "no object given from outside is long enough" does not depend on WLPO. ✓ Stationarity at ω₁ is not carried over, and it is not claimed.

## The rest of §4d

1. *Height alone.* This follows from Theorem 3 (§2a, read). ✓
2. *A preorder of codes.* This is right. Completeness makes the object with preorder homs the poset of classes. Keeping the codes apart forces the join of a constant sequence to be the code itself, which is the nested equation. ✓
3. *BAut of a family.* This is right as stated. The members exist only merely, so closing under a countable operation brings back the stages and their length. ✓
4. *Π X_n of connected groupoids.* π₀ of it is a set by `trunc 0`, and for X_n = BG it is the set of families of G-torsors over ℕ. It is non-trivial exactly when countable choice fails for G-torsors.
   - "By §3, countable choice fails if D holds" is what §3 says: no set of covers of ℕ that refine all others.
   - As a warning for countermodels it is apt. A set-level model of D extends to the kernel only with groupoids that have countable products whose π₀ stays in the category, and question 3 of r2 asks exactly that. ✓

Taylor's coalgebras are marked unread and were not part of this reading.

## Open items

| Item | Owner |
|---|---|
| P-1: one paragraph on the compatibility of the tree maps with the stages | "List wanted results from the literature" |
