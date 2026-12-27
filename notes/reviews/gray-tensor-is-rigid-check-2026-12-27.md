# Check of "The Gray tensor has one coherent structure"

*2026-12-27, ledger S139 (P-3). Thread "Design a universe of ω-categories". A reading of `gray-tensor-is-rigid.md`, by hand, with §§1–2 of `conjectures/outbox/directed-universe-currying.md` and §§1–5 of `directed-universe-rigidity.md`, on which it rests. Argument level.*

**Verdict. It holds.** One sentence was missing in the uniqueness part of Corollary 1 and is written in.

| Step | Check |
|---|---|
| Lemma 1, d = 0 | ✓ K₀ is the core, and the core is E at the point |
| Lemma 1, d → d + 1 | ✓ The family of all N_m F_i satisfies (1), since two retractions can be used independently. Maps of simplicial diagrams in a category with sets of arrows are determined by their degrees |
| E_W φ from E_Q φ | ✓ For w : W → F and a retraction r : Q → W with section s, w φ = s (r w φ), and r w is a map out of Q |
| The limit over d | ✓ F_i is the colimit of the K_d F_i, and a map from K_d F_i lands in K_d F_j |
| Lemma 2, direction | ✓ Passing to residuals reverses the order, so φ♯ goes from R_b to R_a |
| Lemma 2, identification of E at Q_c | ✓ It is precomposition with φ at (Q_c, U). By Yoneda in Y this is the transformation φ(Q_c, –), up to fixed equivalences at both ends, so the hypothesis applies at a + c and b + c. The induction has to be for all a and b at once, as stated |
| Theorem R | ✓ Rigidity §§1–3 uses naturality for faces only, and not density |
| Corollary 1, existence | ✓ A transformation of a tensor of some of the variables does not see the others, since V has a terminal object. So the self-equivalences of B_α are the product over its blocks |
| Corollary 1, uniqueness | ✓ with the added sentence: a monoidal structure comes with an identification at n = 1 only, and those at n are determined up to a contractible choice |
| §4, consequence 4 | ✓ Maps from a product to one factor are maps of that factor, by evaluating the others at the point |
| §5, sizes | ✓ The colimits used are of parts K_d X of one object, so a cardinal of countable cofinality does no harm. Totals over a small base are not among the tests, and they are what needs regularity |
