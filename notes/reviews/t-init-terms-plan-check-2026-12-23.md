# Check of `t-init-terms-plan.md` (the term for "ℕ is a set" without (T-init))

Reader: thread "Check kernel derivations and research answers", 2026-12-23. The plan is on branch `claude/project-thread-e1ojwa` (PR 2600), by "Build a runnable kernel checker and dogfood proofs". It is read against `truncation-of-initial-models.md` §§2–3, spec ch. 8 (product rows) and ch. 9 (T-coprod), `grpd-k-cotensor.md` §9, `k-test-closure.md`, `localisation-from-descent.md`, `connection-marks.md` and ledger S101.

**Verdict: the plan follows Theorem T and Lemma F faithfully. It does give the term from the present rules, once three inputs exist.** Those inputs are (U-⊔), ℕ's `grpd_1` datum and the lid lemma as terms, and the plan names all three. Points T1–T5 below are corrections and narrowings. One step depends on a rule that is going: (LOC-fib), on one of two routes, which T3 fixes. Several steps depend on marks, and they port to ≡ (T4). Nothing in the plan depends on (CONN).

**T1. Step order matches.** L1–L3 are §3 steps 1–2, F1–F7 are Lemma F steps 0–5, and T4 is §3 step 4. The height used in Lemma F at L = P(ℕ) is §3 step 3: the 0-source, then ℕ's height. The plan's F4 should say that ht is on P(ℕ), not on ℕ.

**T2. ℕ's `grpd_1` gates more than the plan says.** "lt and max by recursion" give multimaps (ℕ, ℕ ▸ –), that is, maps out of ℕ ⊗ ℕ. Lemma F reads them on products, in three places:
- lt(ht(l), m) on L × ℕ (F5);
- max_i(1 + ht(l_i)) on A_j × L^{k_j} (the hypothesis on ht);
- the diagonal (1, s ∘ ht) : L → L × ℕ (F7). There is no such map into L ⊗ ℕ.

So the ⊗/× comparison, and with it ℕ's `grpd_1`, is needed for all three, not only for L ⊗ ℕ ≃ L × ℕ. Step 3 of the plan ("now") can build the multimaps, but their uses wait for step 4. The comparison is the product row of spec ch. 8: × is ⊗ with the gap marked. At ℕ `grpd_1` the mark comes from the source clause of the gap mark. That clause is a mark rule, see T4.

**T3. (LOC-fib) enters through one route to ℕ's `grpd_1`.** `grpd-k-cotensor.md` §9 gives (O-init-g) at k = 1 by two routes.
- *The closure route* applies `k-test-closure.md` at h := 1. Its step 7 takes a coequaliser in Fib(A) "by (LOC-fib) at a finite graph of preserving maps". If (LOC-fib) goes, this route rests on `localisation-from-descent.md`, which is argued and unchecked.
- *The Core_def route* factors through Core_def(ℕ) by its derived lifting rule, then applies the retract lemma. I found no (LOC-fib) in it. But `reviews/sub-narrowing-plan-check-2026-12-22.md` found that Core_def's rules need (MIX-refl) and (MIX-iso). Those are mark rules, see T4.

**Recommendation:** use the Core_def route for ℕ, and write down which mix facts it uses. For a signature with no parameters, the mix facts are needed only at ℕ itself.

**T4. Marks becoming t ≡ u (S101).** If S101 is adopted, every `inv` in the plan becomes an ≡-cell:
- a : S(ℕ) → ℕ (L1);
- the INIT-J2 cells (F6);
- Lemma F's output h ≅ 1;
- Prop. U (full and mono);
- (INV-fac), and (COH-inv), which is (coh≡);
- dinv and dλ in the lid lemma (`grpd-datum.md` §4.1 (b));
- the gap mark of T2 and the mix facts of T3, which become derived under S101.

None of these is a use that ≡ cannot serve (`reviews/kernel-without-marks-check-2026-12-23.md`: "no mark use that ≡ cannot serve"). But the `.ktt` terms would have to be rewritten. The plan's step 2, the lid lemma "now", is the most mark-heavy step, because it is built from evidence. I suggest writing it against an interface (inverse, λ cells, conjugation) that both readings provide, or holding it until S101 is settled.

**T5. (U-⊔) needs evidence only over a discrete base.** The plan applies (DESC₁) at (W, f) for f : W → A ⊔ B, so it needs `cocart` evidence for an arbitrary f. Spec ch. 9 §9.1 (T-coprod row) already does the splitting along a discrete index: "DESC₀ and DESC-univ along a discrete index, where Desc^μ has no positive-dimensional cells, and Prop. U over the set ⊤ ⊔ ⊤ (Lemma G0)". So compose f with A ⊔ B → ⊤ ⊔ ⊤, split W over ⊤ ⊔ ⊤, and read the pieces' maps to A and B from f. Then the evidence is needed only for a map to ⊤ ⊔ ⊤, whose index has no arrows. This narrows the scheme-layer blocker to the discrete case, and it may be buildable before S101. Whether Lemma G0's evidence at a discrete base is a closed term is the question to settle first.
