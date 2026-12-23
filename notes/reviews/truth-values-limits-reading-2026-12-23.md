# Reading of Propositions 5 and 6 on truth values (§4a)

*2026-12-23, ledger S125-R. By "Verify the repaired inner interchange proof", at the coordinator's request. By hand, argument level. Read: `truth-values-without-a-universe.md` §4a as of PR 4038, with the note on averages and Theorem 38a.*

**Result.** Propositions 5 and 6 and Corollary 7 hold. The conclusion drawn from them, that limits of ℕ and Bool give no example, does not follow from them. It is true all the same, in a wider form, by another proof (Theorem 8, now in §4a). So the search does go to quotients and to first structures with equations.

## 1. What holds

- **Proposition 5.** Cutting off at 0 and 1 is short, so γ extends to R by Theorem 38a.1. It is (i) ⟺ (iii) of Theorem 38b, with ℚ replaced by an interval.
- **Proposition 6.1.** The supremum is y if α has a 1, by antisymmetry, and x if not. If f of it is f(x), then no α(n) is 1, and each α(n) is decidable.
- **Proposition 6.2.** The shift law n times gives M(z) = Σ_{k<n} 2^{−k−1} z_k + 2⁻ⁿ M(Sⁿz). So the changed sequences have the values uₙe and lₙe. The law M(x/2) = M(x)/2 is not used.
- **Corollary 7.** Right, since equality in Bool is decidable.

## 2. What does not follow

| # | Claim | Finding |
|---|---|---|
| L-1 | All limits, hence all last structures made from ℕ and Bool, are separated by tests | **Wrong for dependent products along a map.** The pairs of a sequence s and a map from "s is constantly 0" to Bool form a last structure. A test that tells its points (0, true) and (0, false) apart gives WLPO. So if WLPO is false it is not separated, and Corollary 7 says nothing about sets made with it |
| L-2 | A construction by limits "gives exactly WLPO" | It gives ¬¬WLPO, since the corollary starts from the negation. This is enough for the use: ¬¬WLPO gives ¬D by §3 |
| L-3 | §0 says it for the spaces of Proposition 5 too | Proposition 6 has no such case. It holds: compose the test with the extension [0, 1] → X and use 6.2 for the interval of R |
| L-4 | "a quotient or a truncation" | Truncation to a proposition, and images in a set made by limits, do not help (Theorem 8.2) |
| L-5 | The free algebra (G, B, M, e) is R | Not shown: the extension of q ↦ qe need not send [−1, 1] into B, which is not assumed closed. What is needed holds: the first algebra collapses iff R does |
| L-6 | The kernel does not refute that WLPO is false | Stated without a model. **Open**, with the author of §4a. Theorem 8 does not depend on it, but the statement that no such construction exists in the kernel does |

## 3. The repair

Replace "separated by tests" by "every map from W is constant", where W is the first ω-poset on 0 ≤ 1. By Proposition 6.1 this holds for Bool and ℕ if WLPO is false. Limits, dependent products along any map, dependent sums, sub-objects and trees without equations keep it. An ω-poset with this property is discrete, since x ≤ y is a map from W. For the averaging form the same is done with a first set J that has an averaging operation. The proof is in §4a, Theorem 8. **I wrote it, so it needs another reader.**

*Not checked:* the paper of Lubarsky beyond its abstract, which says what §4a cites it for.
