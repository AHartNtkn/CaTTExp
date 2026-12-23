# Check: K-theory of Waldhausen categories (`k-theory-additivity.md` §4a)

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request (PRs 3801 and 3802). Argument level. Everything corrected or added below is written into the note.*

**Compared with text:** Fiore and Pieper, *Waldhausen additivity: classical and quasicategorical*, [arXiv:1207.6613v4](https://arxiv.org/abs/1207.6613) (FP), which quotes Waldhausen's Theorem 1.4.2 and Lemma 1.4.3 and discusses McCarthy's proof; Barwick, *On the algebraic K-theory of higher categories*, [arXiv:1204.3607](https://arxiv.org/abs/1204.3607) (B); Lurie, [Lecture 17](https://www.math.ias.edu/~lurie/281notes/Lecture17-Additivity.pdf). **Not compared:** the papers of Waldhausen and McCarthy themselves, which I could not download. What is said of Waldhausen's fibration theorem 1.6.4 and of his sequence for an exact functor is from memory.

## Verdict

| Text | Result |
|---|---|
| Setting, and the statement of Theorem 10 | **right**: the setting is Definition 4.1 of FP and 2.7 of B, E(C) and its cofibrations are Proposition 1.10 of FP, and the theorem is their 4.34 with A = B = C |
| Theorem 10, steps 1 to 4 | **holds**. Two lines added: naturality in n, and why realisation preserves products |
| "All Waldhausen categories" | **needed one more step** (W-1): Waldhausen's theorem also has weak equivalences that are not invertible. Now Corollary 10a |
| Corollary 11, Theorem 12 | **hold**. The cofibrations of S_n C and S_n(F) had not been said (W-2) |
| Theorem 13 (fibration theorem) | the argument **holds, but not from the hypotheses given** (W-3, W-4). They are corrected |
| Proposition 14 | **holds**, with one line (P-1) and one lemma (P-2) added |

## 1. Theorem 10

**Step 2.** Put a := θ\*a and a′ := θ′\*a for short. e′_j ∪_{a′_j} a′_k is e_j ∪_{a_j} a′_k, and its map to e′_k = e_k ∪_{a_k} a′_k is the push-out of e_j ∪_{a_j} a_k → e_k along a_k → a′_k. ✓ Quotients are colimits, so e′_{jk} is the quotient of e′_k by e′_j, and the quotient of e′ by a′ is that of e by a. ✓

**Step 3.** θ^φ is monotone, since m is the last vertex. (θ^φ) ∘ ψ = (θψ)^{φψ}. At φ = 1 all places of (θ^φ)\*a are a_{mm} = 0. So the result is e/θ\*a = q(e), and it is i q(e). q does not change along the homotopy. ✓ *One precision:* naturality in n is needed for data, and not for each n. It holds as the push-out is a functor on the family over Δ of the categories S_n C.

*Comparison.* FP (Lemma 1.15) fix a simplex of s_•A, form the same G_a, and use the same homotopy from 1 to the constant map at m, by push-out of e along θ\*a → (θ^φ)\*a. They need a choice of push-outs that preserves identities, and a second homotopy, because the result is only isomorphic to i ∘ q. Here an isomorphism is a path, so one homotopy is enough. They conclude with "Theorem Â\*" of Jones, Kim, Mhoon, Santhanam, Walker and Grayson, which is step 4 here. Their Lemma 4.23 is the same for quasicategories.

**Step 4.** ✓. That |–| preserves X × Y reduces to X = Δ[m], Y = Δ[n], where the product is the nerve of the poset [m] × [n].

## 2. W-1: weak equivalences

Theorem 10 has the equivalences of C as its weak equivalences. Waldhausen's theorem is about w S_•, for a class w. FP note this difference after their Definition 4.1. B recovers the classical theorem from the one for (∞,1)-categories only when the weak equivalences factor well; FP §0 name the simple maps as a case where they do not. So "additivity for all Waldhausen categories" does not follow by passing to C[w⁻¹].

It does follow directly: chains of k arrows of w form a category C(k) as in the setting, by the gluing axiom, and Theorem 10 for each k gives the statement after realising in k. This is **Corollary 10a**.

## 3. Theorem 12

S_n(F) = S_n A ×_{S_n B} S_{n+1} B has push-outs along cofibrations at each component, since F is exact. The sequence b₀ ↣ b ↠ b/b₀ is one in S_n(F), since b₀ ∪_{b₀} b_i = b_i ↣ b_j. For F = 1_A the family n ↦ S_{n+1} A has an extra degeneracy, over S₀ A = 0. The rest is as in §4. ✓

## 4. Theorem 13

**A ⊂ C.** A is closed under push-outs along cofibrations with quotient in A: x ↣ x′ has the same quotient, so it is in W, and so is 0 → x → x′. Then S_m S_n(A ⊂ C) is the groupoid of the chains of n arrows of S_m C that are cofibrations and in W. ✓ This uses that the cofibrations of A have their quotient in A, which is now said.

Two hypotheses were missing.
- **W-3.** The arrows x ↣ T(f) ↢ y have to be cofibrations of S_m C, which is more than being one at each place. That T is exact with natural cofibrations does not say it. What does is that f ↦ (x ∨ y ↣ T(f)) is exact, for the cofibrations of E(C). From memory this is also how Waldhausen states cylinder functors.
- **W-4.** T(x → y) → y has to be in W, or it is not an object of the category that is contracted. This was not assumed. With it and two out of three, the other conditions of the first version follow, so the list is now shorter: W has two out of three, a cofibration is in W iff its quotient is in A, and there are such cylinders. If all arrows are cofibrations, T(f) := y satisfies this.

With these the contraction 1 → T ← const_y holds in S_m C. ✓

*Comparison.* B, Theorem 9.24, has the same conclusion for a labelled category with "enough cofibrations", meaning that |D_{cW}| → |D_W| is an equivalence for all diagram categories D. His Lemma 9.22 gives this from a functorial replacement of labelled arrows by labelled cofibrations. So the use of cylinders is the same.

## 5. Proposition 14

- *Step 1.* (Δ[m])^e is the nerve of the poset of pairs i ≤ j in [m] under widening, with the last element (0, m). ✓ Both sides preserve colimits in X. ✓
- *Step 2.* x_{ij} = a_{j′i} → x_{ii} = a_{i′i} raises the first index, and x_{ij} → x_{jj} = a_{j′j} the second. ✓
- **P-1.** The note shows that a is determined by x. That every x occurs is one more line: the quotient of x_{in} by the fibre of x_{0n} → x_{0j} is x_{ij}, by the cartesian square.
- **P-2.** "The nerve of Span(C)" is used as a simplicial groupoid. For each n it is the groupoid of chains of spans, but naturality in n is a statement about composites, and L_S is not defined by a nerve. Now **Lemma N**: a diagram of spans gives a covariant family over M × [n], so a functor [n] → L, naturally in n. It is stated for the general form of Theorem 1b. Lemma 9 of §4 uses the same naturality, there called "natural in m". For that use naturality for the functors between the B_n is needed too, and Lemma N over T = Δ and T = Δ × [1] has it.

## 6. Items

| Item | State | Owner |
|---|---|---|
| W-1 to W-4, P-1, P-2 | written into the note | done |
| A reading of Corollary 10a and Lemma N, which I wrote | open | "Check the strict inner interchange proof" |
