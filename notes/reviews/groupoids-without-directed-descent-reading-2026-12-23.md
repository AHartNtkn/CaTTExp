# Reading of `groupoids-without-directed-descent.md` §§1–4

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. Read against `spec/kernel-summary.md` §§6–8 as of that morning. The question asked: does anything in the four proofs use the core or descent at → indirectly, for example through (cells), (img) or a truncation?*

**Verdict.** None of the proofs uses the core or descent at →, directly or indirectly. The claims hold: pushouts of groupoids, ℕ, the staged constructions (effective quotients, BAut(F), sequential colimits) and truncations are groupoids using descent at ≡ only.

| Part | What it uses |
|---|---|
| §1, Q(S) | A last structure with source N ×_S W, where N → S is the free cartesian fibration. On the sheet that fibration is built from the entries of Fib, limits, (coh) and (lift→), with no descent. Q(S) → S is monic by (eqv). Core is not mentioned |
| §2, Theorem 1 | (effective) at ≡, the lift in the glued family, the pushout's universal property, and the monic of §1 |
| §3, Theorem 2 (ℕ) | Lambek ℕ ≃ ⊤ ⊔ ℕ, (effective) at ≡ over a coproduct, and recursion into Q(ℕ). So (cells) can come before descent at →, because D → ℕ is a fibration once ℕ is a groupoid. Only (img) still needs (core-grpd) |
| §4, Theorem 3 | The locus over ℕ (allowed by Theorem 2). "A monic into a groupoid has a groupoid source" (`what-could-still-go.md` §1.4) uses monicity and contraction only, as does moving along an equality. Effective quotients, BAut(F) and the sequential colimit are pushouts under Theorem 1, so "B is a groupoid by recursion into its core" is no longer needed. Truncations are groupoids by the datum on their sort |

**Inputs to name.** None of them is the core or descent at →.
1. "Every map to a groupoid is a fibration", used in §§2 and 4. It holds by contracting the ≡-cell to a refl lift. The sheet asserts it without a pointer, so a derivation should be cited.
2. In §3, ∅ → ℕ must be a fibration. That needs ∅ to be strict initial, which comes from (C1′).
3. Lemma 4 needs (C1′) at V ⊗ I, because Theorem C′ uses (C1′) when W is not a disk. (C1′) is a kernel rule, so this does not affect the claim.
